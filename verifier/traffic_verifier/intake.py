"""Optional intake: a parser's post-processing of one recording's manifest and trace, by a named
profile, applied before monitoring when the caller asks for it (`verify(..., intake="carla")`).

Without an intake the verifier reads the data as delivered: every atom the manifest declares
`absent` is blanked, so a rule that reads it says `unknown`. That is the full specification, which
needs every atom of the vocabulary. A parser (a scene-graph generator or an adapter) that cannot
produce some road-user classes, structure kinds or device kinds declares them absent, and every rule
that asks whether a road user, structure or device is of such a class or kind stays unknown. A
profile states, once per parser, what its absent declarations mean, so that such rules can decide.

The caller chooses the profile for data from its parser. The profile is not tied to a version of
the parser's manifest: it reads whatever manifest it is given (the one delivered with the recording,
or one the data producer provides again later), whatever its `source`, which the record names. Its
rule reads that manifest alone: every atom it declares `absent` that is a membership atom of the
packaged ontology
(`ru.<road-user class>`, `st.<structure kind>`, `dev.<device kind>`), but an abstract structure kind,
is declared `exact`, and so is every kind the profile names as newer than its parser's manifests
where the manifest does not list it; the trace loses that class or kind from every road user's
`unobserved_classes` and every structure's and device's `unobserved_kinds`, so an entity not
classified with it is known not to be one. Every other `absent` atom stays absent: a value attribute
(a number, a time, a count, posture or a per-road-user reading, which no declaration can supply), an
abstract kind, and any other attribute. Any other atom the manifest does not list is not touched
(normalization declares it absent). A trace that lists positively a class or kind its manifest
declares absent contradicts its manifest and is refused.

A profile may also name states its parser's road users or devices never give, each with the entity
that carries it, its field in the trace format and the ontology's value for none: where the manifest
declares such an atom `absent` or does not list it, it is declared `exact`, and every road user (or
device) of every scene that does not state the field is given that value; a value the trace states is
kept. An atom the manifest declares otherwise is left as it is, and no field of it is written.

A profile may also name scene assumption aliases: a parser that states a scene's assumptions under its
own catalogue ids, where an id means, with the same polarity, what an id the rules read means. In
every scene whose `assumptions` list holds such a data id and not its alias, the alias is added right
after the data's entry with the same value; the data's entry is kept, an alias the scene already
states is left as it is, and no entry is added to a scene that does not state the data id.
Intention and fact aliases work the same way: in each intent record whose `values` hold a data id and
not its alias, the alias is added right after the data's value; after each fact record of a data id
whose subjects the scene states no record of the alias for, a record of the alias with the same
subjects and value is added; and a manifest whose `facts` list a data id lists its alias too.

The CARLA profile implements the operator's ruling of 2026-11-24 for the CARLA data and the operator's
decisions of 2026-12-01: a CARLA road user never gives a hand signal (`sig.hand_signal`, given
`no_signal`, "no arm signal given" in ATOMS.md), sounds a horn or a siren, applies a compression
brake, opens a door or lights a warning lamp, and is never disabled (each given `false` or the empty
list); a CARLA device governs no sidewalk, parking space or crosswalk by a record of its own (the
empty list); such a state, or the kind `st.ramp_lane` (newer than the CARLA manifests), that the
manifest does not list is treated as one it declares absent; and the aliases
`asm.way_within_business_or_residential_district` is `asm.business_or_residential_district`,
`asm.way_outside_business_district` is `asm.outside_business_district`, `int.left_turn` is
`int.turn_left` and `fact.same_travel_group` is `fact.travelling_in_same_organized_group`. It is the
same rule, lists,
states and aliases as the pipeline's own intake of training deliveries
(`pipeline/evaluation/overlays/intake.py`, profile `carla`, version `carla-intake-v7`), which in
addition admits only the manifest sources of the deliveries it was written for, and derives the
declared fact `fact.same_travel_group` from each recording's metadata; the verifier receives a trace
and a manifest and no metadata, so it does not derive that fact.
"""
from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path


class IntakeError(ValueError):
    pass


@dataclass(frozen=True)
class Profile:
    """One parser's post-processing: `name`, `version` (the suffix a taken-in manifest's `source`
    gets), the attributes its rule leaves `absent`, the membership atoms it treats as declared absent
    where a manifest does not list them, the ruling it implements, its states not given (atom, the
    entity carrying it, its field path in the trace format, the ontology's value for none), and its
    aliases (data id, alias) of scene assumptions, declared intentions and declared facts."""
    name: str
    version: str
    value_attributes: tuple[str, ...]
    unlisted_absent: tuple[str, ...]
    ruling: str
    not_given: tuple[tuple[str, str, str, object], ...]
    assumption_aliases: tuple[tuple[str, str], ...]
    intent_aliases: tuple[tuple[str, str], ...] = ()
    fact_aliases: tuple[tuple[str, str], ...] = ()


#: the operator's value attributes (2026-11-24): a number, a time, a count, posture fields or a per-user reading
VALUE_ATTRIBUTES = ("kin.gear", "kin.engine_running", "env.civil_time", "ru.occupant_count", "ru.unladen_mass",
                    "ru.rider_posture", "st.curvature", "st.grade", "st.sight_distance", "st.sight_along_way")
#: kinds newer than the CARLA manifests, treated as declared absent where a manifest does not list them (operator, 2026-12-01)
UNLISTED_ABSENT = ("st.ramp_lane",)
#: per-entity states CARLA never gives: atom, entity, field path, the ontology's value for none (operator, 2026-12-01)
NOT_GIVEN = (("sig.hand_signal", "user", "sig.hand_signal", "no_signal"),
             ("sig.horn", "user", "sig.horn", False),
             ("sig.siren", "user", "sig.siren", False),
             ("sig.compression_brake", "user", "sig.compression_brake", False),
             ("sig.door_open", "user", "sig.doors_open", ()),
             ("sig.warning_lamp", "user", "sig.warning_lamps", ()),
             ("ru.disabled", "user", "disabled", False),
             ("dev.governs_sidewalk", "device", "governs_sidewalk", ()),
             ("dev.governs_parking_space", "device", "governs_parking_space", ()),
             ("dev.governs_crossing", "device", "governs_crossing", ()))
#: the scene key of each entity a state not given is written on
ENTITIES = {"user": "users", "device": "devices"}
#: the generator's scene assumption ids and the ids of the same meaning the rules read (operator, 2026-12-01)
ASSUMPTION_ALIASES = (("asm.way_within_business_or_residential_district", "asm.business_or_residential_district"),
                      ("asm.way_outside_business_district", "asm.outside_business_district"))
#: the generator's declared intention ids and the ids of the same meaning the rules read (operator, 2026-12-03)
INTENT_ALIASES = (("int.left_turn", "int.turn_left"),)
#: declared fact ids and the ids of the same meaning the rules read (operator, 2026-12-03)
FACT_ALIASES = (("fact.same_travel_group", "fact.travelling_in_same_organized_group"),)
CARLA = Profile(
    name="carla", version="carla-intake-v7", value_attributes=VALUE_ATTRIBUTES,
    unlisted_absent=UNLISTED_ABSENT,
    ruling="operator 2026-11-24: in the CARLA training data, each recording's own manifest decides: a road-user class, "
           "structure kind or device kind it declares absent is a thing CARLA does not produce, declared exact and not "
           "present; value attributes and the abstract st.travel_region stay absent; "
           "operator 2026-12-01: a CARLA driver never gives a hand signal: sig.hand_signal is declared exact and every "
           "road user not stating one is given no_signal; the boolean states (horn, siren, compression brake, door "
           "open, warning lamp, disabled, a device's sidewalks, parking spaces and crosswalks) are treated alike, "
           "and a state or a kind newer than the manifests (st.ramp_lane) that the manifest does not list is treated "
           "as one it declares absent",
    not_given=NOT_GIVEN, assumption_aliases=ASSUMPTION_ALIASES, intent_aliases=INTENT_ALIASES,
    fact_aliases=FACT_ALIASES)
PROFILES = {p.name: p for p in (CARLA,)}

#: the per-entity unobserved lists of the trace format: scene key, list key, the entity's positive field
LISTS = {"user": ("users", "unobserved_classes", "classes"),
         "structure": ("structures", "unobserved_kinds", "kind"),
         "device": ("devices", "unobserved_kinds", "kind")}
FAMILY = {"user": "ru.", "structure": "st.", "device": "dev."}


def _membership(atom: str, kinds: dict) -> str | None:
    """The list kind an atom is a membership of (`user`, `structure`, `device`), or None."""
    fam, _, name = atom.partition(".")
    if fam == "ru" and name in kinds["classes"]:
        return "user"
    if fam == "st" and name in kinds["structures"]:
        return "structure"
    if fam == "dev" and name in kinds["devices"]:
        return "device"
    return None


class Intake:
    """A profile applied to one recording: `manifest` is the manifest taken in; `scene` takes in one
    scene of its trace in place; `record` says what was done."""

    def __init__(self, name: str, manifest: dict, atom_ids: list[str], kinds_file: Path):
        if name not in PROFILES:
            raise IntakeError(f"no intake profile {name!r}; the package has {sorted(PROFILES)}")
        p = self.profile = PROFILES[name]
        kinds = json.loads(Path(kinds_file).read_text())
        states = tuple(a for a, *_ in p.not_given)
        bad = [a for a in p.value_attributes + states if a not in atom_ids or _membership(a, kinds)] \
            + [a for a, entity, _f, _v in p.not_given if entity not in ENTITIES] \
            + [a for a in p.unlisted_absent if not _membership(a, kinds) or a[3:] in kinds["abstract_structures"]]
        if bad:
            raise IntakeError(f"profile {p.name}: {bad} are not attribute atoms of the packaged ontology")
        source = self.source = str(manifest.get("source") or "")
        atoms = manifest.get("atoms") or {}
        converted, excepted, unlisted = {}, {}, []
        not_given = {a: ("unlisted" if a not in atoms else "absent") for a in states if atoms.get(a, "absent") == "absent"}
        for a in sorted(a for a in set(atom_ids) | set(atoms) if atoms.get(a, "absent") == "absent" and a not in not_given):
            m = _membership(a, kinds)
            if a not in atoms and a not in p.unlisted_absent:
                unlisted.append(a)
            elif m and not (m == "structure" and a[3:] in kinds["abstract_structures"]):
                converted[a] = m
            elif m:
                excepted[a] = "abstract kind"
            elif a in p.value_attributes:
                excepted[a] = "value attribute"
            else:
                excepted[a] = "attribute beyond the lists"
        self.manifest = {**manifest, "atoms": {a: ("exact" if a in converted or a in not_given else v)
                                               for a, v in atoms.items()}}
        self.manifest["atoms"].update((a, "exact") for a in sorted(set(converted) | set(not_given)) if a not in atoms)
        listed = self.manifest.get("facts") or []
        extra = [a for f, a in p.fact_aliases if f in listed and a not in listed]
        if extra:
            self.manifest["facts"] = list(listed) + extra
        if not source.endswith("+" + p.version):
            self.manifest["source"] = source + "+" + p.version
        self.drop = {k: {a[len(FAMILY[k]):] for a, m in converted.items() if m == k} for k in LISTS}
        self.converted, self.excepted = sorted(converted), excepted
        self.converted_unlisted = sorted(a for a in converted if a not in atoms)
        self.unlisted = unlisted
        self.states = tuple(s for s in p.not_given if s[0] in not_given)
        self.not_given, self.given, self.stated = not_given, Counter(), Counter()
        self.removed = {k: Counter() for k in LISTS}
        self.aliases, self.aliased = dict(p.assumption_aliases), Counter()
        self.intent_aliases, self.fact_aliases = dict(p.intent_aliases), dict(p.fact_aliases)

    def scene(self, scene: dict) -> None:
        asm = scene.get("assumptions")
        if asm:
            have, out = {e[0] for e in asm}, []
            for e in asm:
                out.append(e)
                alias = self.aliases.get(e[0])
                if alias and alias not in have:
                    out.append([alias, e[1]])
                    have.add(alias)
                    self.aliased[e[0]] += 1
            scene["assumptions"] = out
        for rec in scene.get("intents") or []:
            have, out = {v[0] for v in rec.get("values") or []}, []
            for v in rec.get("values") or []:
                out.append(v)
                alias = self.intent_aliases.get(v[0])
                if alias and alias not in have:
                    out.append([alias, v[1]])
                    have.add(alias)
                    self.aliased[v[0]] += 1
            if "values" in rec:
                rec["values"] = out
        if scene.get("facts"):
            ident = lambda i, f: (i, tuple(f.get("users") or ()), tuple(f.get("regions") or ()))
            have, out = {ident(f.get("id"), f) for f in scene["facts"]}, []
            for f in scene["facts"]:
                out.append(f)
                alias = self.fact_aliases.get(f.get("id"))
                if alias and ident(alias, f) not in have:
                    out.append({**f, "id": alias})
                    have.add(ident(alias, f))
                    self.aliased[f["id"]] += 1
            scene["facts"] = out
        for kind, (key, lst, pos) in LISTS.items():
            gone = self.drop[kind]
            if not gone:
                continue
            for e in scene.get(key) or []:
                p = e.get(pos)
                hit = sorted(gone & set(p if isinstance(p, list) else [p] if p is not None else []))
                if hit:
                    raise IntakeError(f"scene t={scene.get('t')}: a {kind} lists {hit} positively, a class or kind its "
                                      "manifest declares absent")
                un = e.get(lst)
                if un and gone & set(un):
                    self.removed[kind].update(c for c in un if c in gone)
                    e[lst] = [c for c in un if c not in gone]
        for atom, entity, path, none in self.states:
            *outer, key = path.split(".")
            for e in scene.get(ENTITIES[entity]) or []:
                holder = e
                for k in outer:
                    if holder.get(k) is None:
                        holder[k] = {}
                    holder = holder[k]
                if holder.get(key) is None:
                    holder[key] = list(none) if isinstance(none, tuple) else none
                    self.given[atom] += 1
                else:
                    self.stated[atom] += 1

    def record(self) -> dict:
        return {"profile": self.profile.name, "version": self.profile.version, "ruling": self.profile.ruling,
                "manifest_source": self.source,
                "converted": self.converted, "converted_unlisted": self.converted_unlisted,
                "excepted": self.excepted, "unlisted": self.unlisted,
                "removed": {f"{k} {LISTS[k][1]}": dict(sorted(c.items())) for k, c in self.removed.items() if c},
                "aliased": dict(sorted(self.aliased.items())), "not_given_manifest": self.not_given,
                "not_given": {a: {"given": self.given[a], "stated": self.stated[a]} for a, *_ in self.states}}
