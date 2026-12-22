"""M08E-CANONICALIZATION-PILOT-001-R2: syntetiskt testkontrakt, status UTKAST.

Källpinne som enda projektunderlag:
- dahlinrobert-lgtm/Skog, revision a21ae289133d4caf67ff5a79e9d7e5c4c9b544cd
- tests/fixtures/project_manager_m08d_prototype.py, blob 68a2bd8efe1cead1e92af2f9278ef45ca039efc0
- tests/test_project_manager_m08d.py, blob ed47a87a3f85c6c664a06c6b246f594a5dc29824

BESLUTAT FÖR DETTA UPPDRAG
- Endast de två pinindade filerna får användas som projektunderlag.
- Befintlig M08D-kod får inte ändras.
- Testerna ska vara syntetiska, offline och använda endast standardbiblioteket.
- Ingen publicering eller produktionsändring är godkänd.

BESLUTAT PRODUKTIONSKONTRAKT FÖR CANONICALISERING
- Inga normaliseringsregler är beslutade. Allt som implementeras här är ett
  granskningsförslag, inte ett godkännande av M08D- eller M08E-beteende.

OBSERVERAT NULÄGE I DEN PINNADE M08D-KODEN (INTE NYA BESLUT)
- Repository lagras och fingerprintas som rå sträng och ingår i dedup-nyckeln.
- PR head-SHA ingår inte i work_id men ingår i händelsens fingerprint.
- M08D accepterar 7-64 hextecken för head-SHA, inklusive förkortade SHA.
- Olika head-SHA vid samma tidpunkt ger head_sha=None, kandidater och manuell
  kontroll. Råa repository- och SHA-varianter kan därför ge onödiga konflikter
  eller fragmenterad historik.

FÖRSLAG TILL KONTRAKT, VERSION canonical-v1
1. Repository:
   - Behåll M08D:s syntetiska ASCII-teckenuppsättning och totalgräns 200, men
     kräv två icke-tomma komponenter och avvisa "." samt ".." som komponenter.
     Detta är inte en fullständig validering av GitHubs namngivningsregler.
   - Avvisa omgivande blanksteg, kontrolltecken och icke-ASCII i stället för att
     trimma eller Unicode-normalisera bort tvetydighet.
   - Kanonisk form är owner/repo med ASCII gemener i båda komponenterna.
   - Bevara rå sträng som alias. Ta inte bort ".git", slå inte ihop bindestreck,
     understreck och punkt, och lös inte omdöpen/renames.
2. Head-SHA:
   - Acceptera endast full 40-teckens SHA-1 i detta förslag och kanonisera till
     ASCII gemener. Avvisa förkortade värden och 64-teckensvärden.
   - Expandera aldrig ett prefix genom gissning. SHA-256 och förkortade SHA kräver
     ett separat, algoritmedvetet kontrakt och eventuell legacy-adapter.
   - Head-SHA är en observation, inte en del av PR:ns work_id.
3. Deduplicering och historik:
   - Använd kanoniska fält i semantiska fingeravtryck och en versionsmärkt
     dedup-nyckel. Bevara råa fingeravtryck och varje rå leveransvariant.
   - Samma event-ID med endast skiftlägesvariation är en duplicate, men rå
     proveniens behålls. Semantiskt ändrat innehåll avvisas atomärt.
   - Samma meddelande-ID får inte kopplas om till ett annat event-ID.
   - Samtidiga, olika kanoniska head-SHA förblir tvetydiga och orderoberoende.
   - Legacy-nycklar behålls som alias. Migrering kräver dubbel läsning/mappning;
     gamla poster får inte skrivas om eller kasseras tyst.

R2-KORREKTION OCH UTTRYCKLIG RÅPROVENIENSGRÄNS
- CanonicalObservation och HistoryIndex._canonical_events innehåller endast
  kanoniska semantiska fält. De får aldrig behålla första råa case-varianten.
- Delivery är den kompletta bäraren av rå repository-/head-SHA-proveniens per
  message_id. deliveries är en mängd unika varianter; ankomstordning och exakta
  dubbletter ingår inte i kontraktet. occurrence_count räknar unika event-ID.
- semantic_state() täcker samtliga interna attribut med sorrade mappningar och
  kanoniskt sorterade observationer/leveranser för orderoberoende jämförelse.
- occurred_at normaliseras till UTC före BÅDE råa och kanoniska fingeravtryck.
  Ursprungsrepresentationen av tidszon, offset och lexikal form bevaras INTE.
  EventInput tar en datetime, inte ursprunglig text. "Raw" avser därför rå
  repository-/SHA-case och ID:n, inte rå tidszonsrepresentation. Detta ändrar
  inte semantisk deduplicering och kräver ingen produktionsmigrering.

AVGRÄNSNINGAR
- Detta är en isolerad identitets- och historikmodell, inte en kopia av M08D.
- Pending-replay, merge/konfliktstatus, schemalagd återhämtning, tokenlogik,
  persistens och verified_resolution implementeras inte här.
- Före M08E-integration måste samma kollisionspreflight omfatta pending-händelser
  och samtliga mappningar. Repository-renames och SHA-algoritmer kräver separata
  beslut. Inga nätverksanrop, filskrivningar eller produktionsanrop sker vid körning.

Kör: python3 test_m08e_canonicalization_pilot_001.py
"""

from __future__ import annotations

import copy
import hashlib
import itertools
import json
import re
import unittest
from dataclasses import dataclass, field, replace
from datetime import datetime, timedelta, timezone
from typing import Any, Dict, List, Optional, Set, Tuple

CONTRACT_VERSION = "canonical-v1"
FIXTURE_REVISION = "R2"
STATUS = "UTKAST"
ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}")
REPOSITORY_COMPONENT_RE = re.compile(r"[A-Za-z0-9_.-]+")
SHA1_RE = re.compile(r"[0-9A-Fa-f]{40}")
BASE = datetime(2026, 1, 1, 12, 0, tzinfo=timezone.utc)
SHA_A = "a" * 40
SHA_B = "b" * 40
SHA_C = "c" * 40


def _text(value: Any, name: str, pattern: Optional[re.Pattern[str]] = None) -> str:
    if not isinstance(value, str) or not value:
        raise ValueError(f"{name} must be a non-empty string")
    if value != value.strip():
        raise ValueError(f"{name} must not have surrounding whitespace")
    if len(value) > 200:
        raise ValueError(f"{name} is too long")
    if not value.isascii():
        raise ValueError(f"{name} must be ASCII-only")
    if any(ord(char) < 32 or ord(char) == 127 for char in value):
        raise ValueError(f"{name} contains control characters")
    if pattern is not None and pattern.fullmatch(value) is None:
        raise ValueError(f"{name} has invalid format")
    return value


def canonical_repository(value: Any) -> str:
    """Return the proposed canonical repository or reject ambiguous input."""
    _text(value, "repository")
    parts = value.split("/")
    if len(parts) != 2:
        raise ValueError("repository must contain exactly one slash")
    owner, repo = parts
    if not owner or not repo:
        raise ValueError("repository owner and name must be non-empty")
    if len(repo) > 199:
        raise ValueError("repository name is too long")
    if REPOSITORY_COMPONENT_RE.fullmatch(owner) is None:
        raise ValueError("repository owner has invalid format")
    if REPOSITORY_COMPONENT_RE.fullmatch(repo) is None:
        raise ValueError("repository name has invalid format")
    if owner in {".", ".."} or repo in {".", ".."}:
        raise ValueError("repository components must not be '.' or '..'")
    return f"{owner.lower()}/{repo.lower()}"


def canonical_head_sha(value: Any) -> str:
    """Return lowercase full SHA-1; abbreviations and SHA-256 are out of scope."""
    _text(value, "head_sha", SHA1_RE)
    return value.lower()


def _utc(value: Any) -> datetime:
    if not isinstance(value, datetime) or value.tzinfo is None or value.utcoffset() is None:
        raise ValueError("occurred_at must be a timezone-aware datetime")
    return value.astimezone(timezone.utc)


@dataclass(frozen=True)
class EventInput:
    message_id: str
    github_event_id: str
    kind: str
    repository: str
    entity_id: str
    occurred_at: datetime
    head_sha: Optional[str] = None
    correlation_id: Optional[str] = None


@dataclass(frozen=True)
class CanonicalEvent:
    message_id: str
    github_event_id: str
    kind: str
    repository_raw: str
    repository_canonical: str
    entity_id: str
    occurred_at: datetime
    head_sha_raw: Optional[str]
    head_sha_canonical: Optional[str]
    correlation_id: Optional[str]

    @classmethod
    def from_raw(cls, raw: EventInput) -> "CanonicalEvent":
        message_id = _text(raw.message_id, "message_id", ID_RE)
        github_event_id = _text(raw.github_event_id, "github_event_id", ID_RE)
        kind = _text(raw.kind, "kind", ID_RE)
        if kind not in {"pull_request", "scheduled_workflow"}:
            raise ValueError("kind is not allowlisted")
        entity_id = _text(raw.entity_id, "entity_id", ID_RE)
        repository_canonical = canonical_repository(raw.repository)
        occurred_at = _utc(raw.occurred_at)

        if kind == "pull_request":
            if not entity_id.isdigit():
                raise ValueError("pull_request entity_id must be synthetic digits")
            if raw.head_sha is None:
                raise ValueError("pull_request requires head_sha")
            if raw.correlation_id is not None:
                raise ValueError("pull_request must not have correlation_id")
            head_sha_raw: Optional[str] = raw.head_sha
            head_sha_canonical: Optional[str] = canonical_head_sha(raw.head_sha)
            correlation_id: Optional[str] = None
        else:
            if raw.head_sha is not None:
                raise ValueError("scheduled_workflow must not have head_sha")
            head_sha_raw = None
            head_sha_canonical = None
            correlation_id = _text(raw.correlation_id, "correlation_id", ID_RE)

        return cls(
            message_id=message_id,
            github_event_id=github_event_id,
            kind=kind,
            repository_raw=raw.repository,
            repository_canonical=repository_canonical,
            entity_id=entity_id,
            occurred_at=occurred_at,
            head_sha_raw=head_sha_raw,
            head_sha_canonical=head_sha_canonical,
            correlation_id=correlation_id,
        )

    def payload(self, include_message: bool, canonical: bool) -> Dict[str, Any]:
        result: Dict[str, Any] = {
            "github_event_id": self.github_event_id,
            "kind": self.kind,
            "repository": self.repository_canonical if canonical else self.repository_raw,
            "entity_id": self.entity_id,
            "occurred_at": self.occurred_at.isoformat(),
            "head_sha": self.head_sha_canonical if canonical else self.head_sha_raw,
            "correlation_id": self.correlation_id,
        }
        if include_message:
            result["message_id"] = self.message_id
        return result

    def fingerprint(self, include_message: bool, canonical: bool) -> str:
        encoded = json.dumps(
            self.payload(include_message, canonical),
            ensure_ascii=False,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        return hashlib.sha256(encoded).hexdigest()


def identity(event: CanonicalEvent) -> Tuple[str, str, str]:
    """Return versioned canonical key, M08D-style legacy alias and work ID."""
    canonical_key = json.dumps(
        [CONTRACT_VERSION, event.repository_canonical, event.kind, event.entity_id, event.correlation_id],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    legacy_key = json.dumps(
        [event.repository_raw, event.kind, event.entity_id, event.correlation_id],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    digest = hashlib.sha256(canonical_key.encode("utf-8")).hexdigest()[:20].upper()
    return canonical_key, legacy_key, f"WI-{digest}"


@dataclass(frozen=True)
class Delivery:
    event_id: str
    message_id: str
    occurred_at: datetime
    repository_raw: str
    repository_canonical: str
    head_sha_raw: Optional[str]
    head_sha_canonical: Optional[str]
    canonical_github_fingerprint: str
    raw_github_fingerprint: str
    canonical_message_fingerprint: str
    raw_message_fingerprint: str


@dataclass(frozen=True)
class CanonicalObservation:
    """Semantic event state only; raw delivery variants live in Delivery."""

    event_id: str
    kind: str
    repository_canonical: str
    entity_id: str
    occurred_at: datetime
    head_sha_canonical: Optional[str]
    correlation_id: Optional[str]
    canonical_github_fingerprint: str

    def snapshot(self) -> Dict[str, Any]:
        return {
            "event_id": self.event_id,
            "kind": self.kind,
            "repository_canonical": self.repository_canonical,
            "entity_id": self.entity_id,
            "occurred_at": self.occurred_at.isoformat(),
            "head_sha_canonical": self.head_sha_canonical,
            "correlation_id": self.correlation_id,
            "canonical_github_fingerprint": self.canonical_github_fingerprint,
        }


def _json_order(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def delivery_snapshot(item: Delivery) -> Dict[str, Any]:
    return {
        "event_id": item.event_id,
        "message_id": item.message_id,
        "occurred_at": item.occurred_at.isoformat(),
        "repository_raw": item.repository_raw,
        "repository_canonical": item.repository_canonical,
        "head_sha_raw": item.head_sha_raw,
        "head_sha_canonical": item.head_sha_canonical,
        "canonical_github_fingerprint": item.canonical_github_fingerprint,
        "raw_github_fingerprint": item.raw_github_fingerprint,
        "canonical_message_fingerprint": item.canonical_message_fingerprint,
        "raw_message_fingerprint": item.raw_message_fingerprint,
    }


@dataclass
class WorkItem:
    work_id: str
    dedup_key: str
    repository_canonical: str
    kind: str
    entity_id: str
    created_at: datetime
    updated_at: datetime
    repository_aliases: Set[str] = field(default_factory=set)
    legacy_dedup_keys: Set[str] = field(default_factory=set)
    deliveries: Set[Delivery] = field(default_factory=set)
    observations: Dict[str, CanonicalObservation] = field(default_factory=dict)
    message_ids: Set[str] = field(default_factory=set)
    github_event_ids: Set[str] = field(default_factory=set)

    def head_state(self) -> Tuple[Optional[str], bool, List[str]]:
        observations = [
            item for item in self.observations.values() if item.head_sha_canonical is not None
        ]
        if not observations:
            return None, False, []
        latest = max(item.occurred_at for item in observations)
        candidates = sorted(
            {
                item.head_sha_canonical
                for item in observations
                if item.occurred_at == latest and item.head_sha_canonical is not None
            }
        )
        ambiguous = len(candidates) > 1
        return (None if ambiguous else candidates[0]), ambiguous, candidates

    def snapshot(self) -> Dict[str, Any]:
        head_sha, ambiguous, candidates = self.head_state()
        deliveries = sorted(
            (delivery_snapshot(item) for item in self.deliveries), key=_json_order
        )
        observations = sorted(
            (item.snapshot() for item in self.observations.values()), key=_json_order
        )
        return {
            "work_id": self.work_id,
            "dedup_key": self.dedup_key,
            "repository_canonical": self.repository_canonical,
            "repository_aliases": sorted(self.repository_aliases),
            "legacy_dedup_keys": sorted(self.legacy_dedup_keys),
            "kind": self.kind,
            "entity_id": self.entity_id,
            "head_sha": head_sha,
            "head_sha_ambiguous": ambiguous,
            "head_sha_candidates": candidates,
            "message_ids": sorted(self.message_ids),
            "github_event_ids": sorted(self.github_event_ids),
            "occurrence_count": len(self.github_event_ids),
            "created_at": self.created_at.isoformat(),
            "updated_at": self.updated_at.isoformat(),
            "observations": observations,
            "deliveries": deliveries,
        }


class HistoryIndex:
    """In-memory proposal with preflight before every mutation."""

    def __init__(self) -> None:
        self.tasks: Dict[str, WorkItem] = {}
        self._canonical_events: Dict[str, CanonicalObservation] = {}
        self._event_canonical_fps: Dict[str, str] = {}
        self._event_work: Dict[str, str] = {}
        self._message_canonical_fps: Dict[str, str] = {}
        self._message_event: Dict[str, str] = {}
        self._canonical_key_work: Dict[str, str] = {}
        self._legacy_key_work: Dict[str, str] = {}
        self._work_keys: Dict[str, str] = {}

    def ingest(self, raw: EventInput) -> Dict[str, Any]:
        event = CanonicalEvent.from_raw(raw)
        canonical_key, legacy_key, work_id = identity(event)
        canonical_github_fp = event.fingerprint(include_message=False, canonical=True)
        raw_github_fp = event.fingerprint(include_message=False, canonical=False)
        canonical_message_fp = event.fingerprint(include_message=True, canonical=True)
        raw_message_fp = event.fingerprint(include_message=True, canonical=False)
        observation = CanonicalObservation(
            event_id=event.github_event_id,
            kind=event.kind,
            repository_canonical=event.repository_canonical,
            entity_id=event.entity_id,
            occurred_at=event.occurred_at,
            head_sha_canonical=event.head_sha_canonical,
            correlation_id=event.correlation_id,
            canonical_github_fingerprint=canonical_github_fp,
        )

        # All collision checks happen before any mutation.
        if event.github_event_id in self._event_canonical_fps:
            if self._event_canonical_fps[event.github_event_id] != canonical_github_fp:
                raise ValueError("github_event_id reused with different canonical content")
            if self._event_work.get(event.github_event_id) != work_id:
                raise ValueError("github_event_id maps to a different work item")
        if event.message_id in self._message_event:
            if self._message_event[event.message_id] != event.github_event_id:
                raise ValueError("message_id cannot be relinked to another github_event_id")
            if self._message_canonical_fps[event.message_id] != canonical_message_fp:
                raise ValueError("message_id reused with different canonical content")
        if self._canonical_key_work.get(canonical_key, work_id) != work_id:
            raise ValueError("canonical dedup key collision")
        if self._legacy_key_work.get(legacy_key, work_id) != work_id:
            raise ValueError("legacy dedup key collision")
        if self._work_keys.get(work_id, canonical_key) != canonical_key:
            raise ValueError("work_id hash collision")

        duplicate = event.github_event_id in self._event_canonical_fps
        task = self.tasks.get(work_id)
        if duplicate and task is None:
            raise ValueError("duplicate event has no work item")

        # An exact redelivery is fully idempotent, including provenance state.
        if duplicate and task is not None:
            exact = any(
                item.event_id == event.github_event_id
                and item.message_id == event.message_id
                and item.raw_github_fingerprint == raw_github_fp
                and item.raw_message_fingerprint == raw_message_fp
                for item in task.deliveries
            )
            if exact:
                return {"action": "duplicate", "work_id": work_id, "task": task.snapshot()}

        created = task is None
        if task is None:
            task = WorkItem(
                work_id=work_id,
                dedup_key=canonical_key,
                repository_canonical=event.repository_canonical,
                kind=event.kind,
                entity_id=event.entity_id,
                created_at=event.occurred_at,
                updated_at=event.occurred_at,
            )
            self.tasks[work_id] = task

        task.repository_aliases.add(event.repository_raw)
        task.legacy_dedup_keys.add(legacy_key)
        task.message_ids.add(event.message_id)
        task.deliveries.add(
            Delivery(
                event_id=event.github_event_id,
                message_id=event.message_id,
                occurred_at=event.occurred_at,
                repository_raw=event.repository_raw,
                repository_canonical=event.repository_canonical,
                head_sha_raw=event.head_sha_raw,
                head_sha_canonical=event.head_sha_canonical,
                canonical_github_fingerprint=canonical_github_fp,
                raw_github_fingerprint=raw_github_fp,
                canonical_message_fingerprint=canonical_message_fp,
                raw_message_fingerprint=raw_message_fp,
            )
        )

        if not duplicate:
            task.github_event_ids.add(event.github_event_id)
            task.observations[event.github_event_id] = observation
            task.created_at = min(task.created_at, event.occurred_at)
            task.updated_at = max(task.updated_at, event.occurred_at)
            self._canonical_events[event.github_event_id] = observation
            self._event_canonical_fps[event.github_event_id] = canonical_github_fp
            self._event_work[event.github_event_id] = work_id

        self._message_event[event.message_id] = event.github_event_id
        self._message_canonical_fps[event.message_id] = canonical_message_fp
        self._canonical_key_work[canonical_key] = work_id
        self._legacy_key_work[legacy_key] = work_id
        self._work_keys[work_id] = canonical_key

        action = "duplicate" if duplicate else ("create" if created else "update")
        return {"action": action, "work_id": work_id, "task": task.snapshot()}

    def snapshot(self) -> Dict[str, Any]:
        return {
            "tasks": [self.tasks[key].snapshot() for key in sorted(self.tasks)],
            "event_count": len(self._event_canonical_fps),
            "message_count": len(self._message_event),
            "canonical_key_work": dict(sorted(self._canonical_key_work.items())),
            "legacy_key_work": dict(sorted(self._legacy_key_work.items())),
            "work_keys": dict(sorted(self._work_keys.items())),
        }

    def semantic_state(self) -> Dict[str, Any]:
        """Cover every internal attribute with order-normalized comparison data."""
        return {
            "tasks": [self.tasks[key].snapshot() for key in sorted(self.tasks)],
            "_canonical_events": [
                self._canonical_events[key].snapshot() for key in sorted(self._canonical_events)
            ],
            "_event_canonical_fps": dict(sorted(self._event_canonical_fps.items())),
            "_event_work": dict(sorted(self._event_work.items())),
            "_message_canonical_fps": dict(sorted(self._message_canonical_fps.items())),
            "_message_event": dict(sorted(self._message_event.items())),
            "_canonical_key_work": dict(sorted(self._canonical_key_work.items())),
            "_legacy_key_work": dict(sorted(self._legacy_key_work.items())),
            "_work_keys": dict(sorted(self._work_keys.items())),
        }


def event(number: int, kind: str = "pull_request", hour: int = 0, **changes: Any) -> EventInput:
    values: Dict[str, Any] = {
        "message_id": f"msg-{number}",
        "github_event_id": f"gh-{number}",
        "kind": kind,
        "repository": "Synthetic/Example",
        "entity_id": "42" if kind == "pull_request" else "wf-1",
        "occurred_at": BASE + timedelta(hours=hour),
        "head_sha": SHA_A if kind == "pull_request" else None,
        "correlation_id": None if kind == "pull_request" else "build-step",
    }
    values.update(changes)
    return EventInput(**values)


def shared_event_variants() -> Tuple[EventInput, EventInput, EventInput]:
    """Three raw deliveries of one canonical github_event_id."""
    first = event(
        1,
        message_id="msg-a",
        github_event_id="gh-shared",
        repository="Synthetic/Example",
        head_sha=SHA_A.upper(),
    )
    second = event(
        2,
        message_id="msg-b",
        github_event_id="gh-shared",
        repository="synthetic/example",
        head_sha=SHA_A,
    )
    third = event(
        3,
        message_id="msg-c",
        github_event_id="gh-shared",
        repository="SYNTHETIC/EXAMPLE",
        head_sha=SHA_A.upper(),
    )
    return first, second, third


class CanonicalizationContractTests(unittest.TestCase):
    def test_01_repository_ascii_case_is_canonicalized(self) -> None:
        self.assertEqual(canonical_repository("Synthetic/Example"), "synthetic/example")
        self.assertEqual(canonical_repository("OWNER/Repo"), "owner/repo")

    def test_02_repository_punctuation_and_git_suffix_are_preserved(self) -> None:
        self.assertEqual(canonical_repository("Owner/Repo.git"), "owner/repo.git")
        self.assertNotEqual(canonical_repository("Owner/Repo.git"), canonical_repository("owner/repo"))
        self.assertEqual(
            len(
                {
                    canonical_repository("owner/a-b"),
                    canonical_repository("owner/a_b"),
                    canonical_repository("owner/a.b"),
                }
            ),
            3,
        )

    def test_03_repository_rejects_ambiguous_inputs(self) -> None:
        invalid = [
            "",
            " owner/repo",
            "owner/repo ",
            "owner//repo",
            "owner/repo/extra",
            "/repo",
            "owner/",
            "./repo",
            "owner/..",
            "ägare/repo",
            "owner/répo",
            "ｏｗｎｅｒ/repo",
            "owner/re po",
            "owner/repo\n",
            None,
            7,
        ]
        for value in invalid:
            with self.subTest(value=value), self.assertRaises(ValueError):
                canonical_repository(value)

    def test_04_full_head_sha_is_lowercased(self) -> None:
        self.assertEqual(canonical_head_sha(SHA_A.upper()), SHA_A)

    def test_05_head_sha_rejects_abbreviations_ambiguity_and_bad_hex(self) -> None:
        invalid = ["a" * 7, "a" * 39, "a" * 41, "a" * 64, "g" * 40, " " + SHA_A, SHA_A + "\n", None]
        for value in invalid:
            with self.subTest(value=value), self.assertRaises(ValueError):
                canonical_head_sha(value)

    def test_06_identity_is_versioned_and_excludes_head_sha(self) -> None:
        first = CanonicalEvent.from_raw(event(1, head_sha=SHA_A))
        second = CanonicalEvent.from_raw(event(1, head_sha=SHA_B))
        canonical_key, legacy_key, work_id = identity(first)
        self.assertIn(CONTRACT_VERSION, canonical_key)
        self.assertNotEqual(canonical_key, legacy_key)
        self.assertNotIn(SHA_A, canonical_key)
        self.assertEqual(work_id, identity(second)[2])
        self.assertNotEqual(work_id, "WI-" + hashlib.sha256(legacy_key.encode()).hexdigest()[:20].upper())

    def test_07_repository_case_variants_share_identity_and_keep_aliases(self) -> None:
        index = HistoryIndex()
        first = index.ingest(event(1, "scheduled_workflow", repository="Synthetic/Example"))
        second = index.ingest(event(2, "scheduled_workflow", 1, repository="synthetic/example"))
        self.assertEqual(first["work_id"], second["work_id"])
        self.assertEqual(len(index.tasks), 1)
        task = second["task"]
        self.assertEqual(task["occurrence_count"], 2)
        self.assertEqual(task["repository_aliases"], ["Synthetic/Example", "synthetic/example"])
        self.assertEqual(len(task["legacy_dedup_keys"]), 2)

    def test_08_punctuation_and_renames_remain_distinct(self) -> None:
        index = HistoryIndex()
        repositories = ["owner/a-b", "owner/a_b", "owner/a.b", "old/name", "new/name"]
        for number, repository in enumerate(repositories, 1):
            index.ingest(event(number, "scheduled_workflow", repository=repository))
        self.assertEqual(len(index.tasks), len(repositories))

    def test_09_head_sha_changes_observation_not_work_identity(self) -> None:
        index = HistoryIndex()
        first = index.ingest(event(1, head_sha=SHA_A))
        second = index.ingest(event(2, hour=1, head_sha=SHA_B))
        self.assertEqual(first["work_id"], second["work_id"])
        self.assertEqual(len(index.tasks), 1)
        self.assertEqual(second["task"]["head_sha"], SHA_B)
        self.assertEqual(second["task"]["occurrence_count"], 2)
        self.assertEqual(len(second["task"]["deliveries"]), 2)

    def test_10_head_case_variants_are_not_false_ambiguity(self) -> None:
        index = HistoryIndex()
        index.ingest(event(1, head_sha=SHA_A.upper()))
        result = index.ingest(event(2, head_sha=SHA_A))
        self.assertEqual(result["task"]["head_sha"], SHA_A)
        self.assertFalse(result["task"]["head_sha_ambiguous"])
        self.assertEqual(result["task"]["head_sha_candidates"], [SHA_A])
        self.assertEqual(result["task"]["occurrence_count"], 2)

    def test_11_distinct_heads_at_same_time_are_order_independent_ambiguity(self) -> None:
        sources = [event(1, head_sha=SHA_A), event(2, head_sha=SHA_B)]
        outcomes = []
        for order in itertools.permutations(sources):
            index = HistoryIndex()
            for source in order:
                result = index.ingest(source)
            outcomes.append(result["task"])
        self.assertTrue(all(item == outcomes[0] for item in outcomes))
        self.assertIsNone(outcomes[0]["head_sha"])
        self.assertTrue(outcomes[0]["head_sha_ambiguous"])
        self.assertEqual(outcomes[0]["head_sha_candidates"], [SHA_A, SHA_B])

    def test_12_full_history_converges_for_all_orderings(self) -> None:
        sources = [
            event(1, hour=0, head_sha=SHA_A),
            event(2, hour=1, head_sha=SHA_B),
            event(3, hour=2, head_sha=SHA_C),
        ]
        outcomes = []
        for order in itertools.permutations(sources):
            index = HistoryIndex()
            for source in order:
                index.ingest(source)
            outcomes.append(index.snapshot())
        self.assertTrue(all(item == outcomes[0] for item in outcomes))
        self.assertEqual(outcomes[0]["tasks"][0]["head_sha"], SHA_C)
        self.assertEqual(len(outcomes[0]["tasks"][0]["deliveries"]), 3)

    def test_13_exact_redelivery_is_fully_idempotent(self) -> None:
        index = HistoryIndex()
        source = event(1)
        index.ingest(source)
        before = copy.deepcopy(index.__dict__)
        result = index.ingest(source)
        self.assertEqual(result["action"], "duplicate")
        self.assertEqual(index.__dict__, before)

    def test_14_case_only_redelivery_preserves_raw_provenance_without_new_occurrence(self) -> None:
        index = HistoryIndex()
        first = event(1, repository="Synthetic/Example", head_sha=SHA_A.upper())
        index.ingest(first)
        variant = replace(
            first,
            message_id="msg-1-copy",
            repository="synthetic/example",
            head_sha=SHA_A,
        )
        result = index.ingest(variant)
        task = result["task"]
        self.assertEqual(result["action"], "duplicate")
        self.assertEqual(task["occurrence_count"], 1)
        self.assertEqual(task["message_ids"], ["msg-1", "msg-1-copy"])
        self.assertEqual(len(task["deliveries"]), 2)
        self.assertEqual(len(task["observations"]), 1)
        self.assertEqual(
            {item["repository_raw"] for item in task["deliveries"]},
            {"Synthetic/Example", "synthetic/example"},
        )
        self.assertEqual(
            {item["head_sha_raw"] for item in task["deliveries"]},
            {SHA_A.upper(), SHA_A},
        )
        self.assertEqual(len({item["raw_github_fingerprint"] for item in task["deliveries"]}), 2)
        self.assertEqual(len({item["canonical_github_fingerprint"] for item in task["deliveries"]}), 1)

    def test_15_semantic_event_mutation_is_rejected_atomically(self) -> None:
        for changes in ({"head_sha": SHA_B}, {"repository": "synthetic/other"}):
            with self.subTest(changes=changes):
                index = HistoryIndex()
                source = event(1)
                index.ingest(source)
                before = copy.deepcopy(index.__dict__)
                with self.assertRaises(ValueError):
                    index.ingest(replace(source, **changes))
                self.assertEqual(index.__dict__, before)

    def test_16_message_id_cannot_be_relinked_atomically(self) -> None:
        index = HistoryIndex()
        index.ingest(event(1))
        before = copy.deepcopy(index.__dict__)
        with self.assertRaises(ValueError):
            index.ingest(replace(event(2), message_id="msg-1"))
        self.assertEqual(index.__dict__, before)

    def test_17_invalid_late_event_leaves_state_unchanged(self) -> None:
        index = HistoryIndex()
        index.ingest(event(1))
        before = copy.deepcopy(index.__dict__)
        with self.assertRaises(ValueError):
            index.ingest(event(2, head_sha="aaaaaaa"))
        self.assertEqual(index.__dict__, before)

    def test_18_injected_legacy_key_collision_is_rejected_atomically(self) -> None:
        index = HistoryIndex()
        source = event(1)
        canonical = CanonicalEvent.from_raw(source)
        _, legacy_key, _ = identity(canonical)
        index._legacy_key_work[legacy_key] = "WI-INJECTED-CONFLICT"
        before = copy.deepcopy(index.__dict__)
        with self.assertRaisesRegex(ValueError, "legacy dedup key collision"):
            index.ingest(source)
        self.assertEqual(index.__dict__, before)

    def test_19_injected_work_id_collision_is_rejected_atomically(self) -> None:
        index = HistoryIndex()
        source = event(1)
        canonical = CanonicalEvent.from_raw(source)
        canonical_key, _, work_id = identity(canonical)
        index._work_keys[work_id] = canonical_key + "-injected-conflict"
        before = copy.deepcopy(index.__dict__)
        with self.assertRaisesRegex(ValueError, "work_id hash collision"):
            index.ingest(source)
        self.assertEqual(index.__dict__, before)

    def test_20_distinct_repositories_isolate_identical_head_history(self) -> None:
        index = HistoryIndex()
        first = index.ingest(event(1, repository="owner/a-b", head_sha=SHA_A))
        second = index.ingest(event(2, repository="owner/a_b", head_sha=SHA_A))
        self.assertNotEqual(first["work_id"], second["work_id"])
        self.assertEqual(len(index.tasks), 2)
        self.assertTrue(all(task["occurrence_count"] == 1 for task in index.snapshot()["tasks"]))

    def test_21_case_variant_orders_match_snapshot_and_full_semantic_state(self) -> None:
        first, second, _ = shared_event_variants()
        outcomes = []
        for order in ((first, second), (second, first)):
            index = HistoryIndex()
            for source in order:
                index.ingest(source)
            semantic = index.semantic_state()
            self.assertEqual(set(semantic), set(index.__dict__))
            outcomes.append((index.snapshot(), semantic, index.__dict__, index))

        baseline_snapshot, baseline_semantic, baseline_internal, baseline_index = outcomes[0]
        for snapshot, semantic, internal, _ in outcomes[1:]:
            self.assertEqual(snapshot, baseline_snapshot)
            self.assertEqual(semantic, baseline_semantic)
            self.assertEqual(internal, baseline_internal)

        task = baseline_snapshot["tasks"][0]
        self.assertEqual(task["occurrence_count"], 1)
        self.assertEqual(len(task["observations"]), 1)
        self.assertEqual(len(task["deliveries"]), 2)
        self.assertEqual(task["message_ids"], ["msg-a", "msg-b"])
        self.assertEqual(
            {item["repository_raw"] for item in task["deliveries"]},
            {"Synthetic/Example", "synthetic/example"},
        )
        self.assertEqual(
            {item["head_sha_raw"] for item in task["deliveries"]},
            {SHA_A.upper(), SHA_A},
        )
        self.assertNotIn("repository_raw", task["observations"][0])
        self.assertNotIn("head_sha_raw", task["observations"][0])
        self.assertNotIn("message_id", task["observations"][0])
        canonical_event = baseline_semantic["_canonical_events"][0]
        self.assertNotIn("repository_raw", canonical_event)
        self.assertNotIn("head_sha_raw", canonical_event)
        self.assertNotIn("message_id", canonical_event)
        self.assertEqual(len(baseline_index.tasks), 1)

    def test_22_three_variants_exact_duplicates_and_followup_all_permutations(self) -> None:
        first, second, third = shared_event_variants()
        followup = event(
            9,
            hour=1,
            message_id="msg-9",
            github_event_id="gh-9",
            repository="synthetic/example",
            head_sha=SHA_B,
        )
        deliveries = (
            first,
            second,
            third,
            replace(first),
            replace(second),
            replace(third),
            followup,
        )
        orders = set(itertools.permutations(deliveries))
        self.assertEqual(len(orders), 630)

        baseline_snapshot = None
        baseline_semantic = None
        baseline_internal = None
        for order in orders:
            index = HistoryIndex()
            for source in order:
                index.ingest(source)
            snapshot = index.snapshot()
            semantic = index.semantic_state()
            self.assertEqual(set(semantic), set(index.__dict__))
            if baseline_snapshot is None:
                baseline_snapshot = snapshot
                baseline_semantic = semantic
                baseline_internal = index.__dict__
            else:
                self.assertEqual(snapshot, baseline_snapshot)
                self.assertEqual(semantic, baseline_semantic)
                self.assertEqual(index.__dict__, baseline_internal)

        assert baseline_snapshot is not None
        assert baseline_semantic is not None
        task = baseline_snapshot["tasks"][0]
        self.assertEqual(baseline_snapshot["event_count"], 2)
        self.assertEqual(baseline_snapshot["message_count"], 4)
        self.assertEqual(task["occurrence_count"], 2)
        self.assertEqual(len(task["observations"]), 2)
        self.assertEqual(len(task["deliveries"]), 4)
        self.assertEqual(task["message_ids"], ["msg-9", "msg-a", "msg-b", "msg-c"])
        self.assertEqual(task["head_sha"], SHA_B)

        shared = [item for item in task["deliveries"] if item["event_id"] == "gh-shared"]
        self.assertEqual(len(shared), 3)
        self.assertEqual(
            {item["repository_raw"] for item in shared},
            {"Synthetic/Example", "synthetic/example", "SYNTHETIC/EXAMPLE"},
        )
        self.assertEqual(
            {item["head_sha_raw"] for item in shared}, {SHA_A.upper(), SHA_A}
        )
        self.assertEqual(len({item["raw_github_fingerprint"] for item in shared}), 3)
        self.assertEqual(len({item["canonical_github_fingerprint"] for item in shared}), 1)
        self.assertEqual(len({item["message_id"] for item in shared}), 3)

    def test_23_collision_and_atomicity_survive_case_variant_history(self) -> None:
        first, second, third = shared_event_variants()
        index = HistoryIndex()
        index.ingest(first)
        index.ingest(second)
        before = copy.deepcopy(index.__dict__)
        with self.assertRaises(ValueError):
            index.ingest(replace(third, head_sha=SHA_B))
        self.assertEqual(index.__dict__, before)
        task = index.snapshot()["tasks"][0]
        self.assertEqual(task["occurrence_count"], 1)
        self.assertEqual(len(task["deliveries"]), 2)

    def test_24_timezone_representation_is_explicitly_not_preserved(self) -> None:
        utc_input = event(1, occurred_at=BASE)
        offset_input = event(
            1, occurred_at=BASE.astimezone(timezone(timedelta(hours=1)))
        )
        utc_event = CanonicalEvent.from_raw(utc_input)
        offset_event = CanonicalEvent.from_raw(offset_input)
        self.assertNotEqual(offset_input.occurred_at.isoformat(), BASE.isoformat())
        self.assertEqual(utc_event.occurred_at, offset_event.occurred_at)
        self.assertEqual(
            utc_event.fingerprint(include_message=False, canonical=False),
            offset_event.fingerprint(include_message=False, canonical=False),
        )
        self.assertEqual(
            utc_event.fingerprint(include_message=False, canonical=True),
            offset_event.fingerprint(include_message=False, canonical=True),
        )

        index = HistoryIndex()
        index.ingest(utc_input)
        before = copy.deepcopy(index.__dict__)
        result = index.ingest(offset_input)
        self.assertEqual(result["action"], "duplicate")
        self.assertEqual(index.__dict__, before)


if __name__ == "__main__":
    unittest.main(verbosity=2)
