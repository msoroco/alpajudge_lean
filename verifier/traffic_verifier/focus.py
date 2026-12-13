"""Focus: reduce an aligned trace's intersections and carriers (lanes and roadways) to those that
concern its subject, so that rules ranging over every intersection and every pair of carriers do not
spend their time on regions the subject never comes near.

Kept, every structure of another kind, every road user and every device. Of the intersections, those
the subject occupies at some observation or enters by a carrier it occupies (the carrier's
`lane.enters_intersection`). Of the carriers: every carrier some road user occupies at some
observation; every lane entering a kept intersection; every carrier such a lane leads to
(`lane.leads_to`: the paths through the intersection, turns included); and the left and right
neighbours (`lane.left`, `lane.right`) of every carrier kept so far. A lane's place among its lanes
(`lane.ordinal`, `lane.count`) is its own, so a kept lane keeps it.

A dropped region that lists an unobserved kind (one the source cannot rule out, such as a crosswalk
on any surface) is no longer a possible region of that kind; the record counts those regions.

The focus decides from occupancy, so it is applied only where occupancy is known: every scene names
the subject, and in every scene the occupancy of every road user present is observed
(`occupancy_observed` true, or listing each track). Otherwise the trace is left whole and the record
says why.
"""
from __future__ import annotations

import json
from pathlib import Path

from .normalize import _scenes

CARRIERS = ("lane", "roadway")


def _observed(s: dict) -> bool:
    obs = s.get("occupancy_observed")
    if obs is True:
        return True
    tracks = {u.get("track") for u in s.get("users") or []}
    return isinstance(obs, list) and tracks <= set(obs)


def plan(trace: Path) -> dict:
    """What the focus keeps of a trace: {"applied": bool, "reason"?, "drop": set of region ids, counts}."""
    ego, kind, masked, enters, leads, sides = None, {}, set(), {}, {}, {}
    occupied, ego_occupied = set(), set()
    for s in _scenes(trace):
        subj = s.get("subject")
        if subj is None or (ego is not None and subj != ego):
            return {"applied": False, "reason": f"scene t={s.get('t')} names no single subject", "drop": set()}
        ego = subj
        if not _observed(s):
            return {"applied": False, "reason": f"scene t={s.get('t')}: the occupancy of some road user is not observed",
                    "drop": set()}
        for x in s.get("structures") or []:
            r = x.get("id")
            kind[r] = x.get("kind")
            if x.get("unobserved_kinds"):
                masked.add(r)
            ln = x.get("lane") or {}
            if ln.get("enters_intersection") is not None:
                enters[r] = ln["enters_intersection"]
            leads.setdefault(r, set()).update(ln.get("leads_to") or [])
            sides.setdefault(r, set()).update(v for v in (ln.get("left"), ln.get("right")) if v is not None)
        for t, r in s.get("occupies") or []:
            occupied.add(r)
            if t == ego:
                ego_occupied.add(r)
    if ego is None:
        return {"applied": False, "reason": "the trace has no scene", "drop": set()}
    inter = {r for r, k in kind.items() if k == "intersection"}
    carriers = {r for r, k in kind.items() if k in CARRIERS}
    keep_inter = (ego_occupied & inter) | {enters[r] for r in ego_occupied if r in enters}
    entering = {r for r, i in enters.items() if i in keep_inter}
    keep = (occupied | entering | set().union(*(leads.get(r, set()) for r in entering))) & carriers
    keep |= set().union(*(sides.get(r, set()) for r in keep)) & carriers
    drop = (inter - keep_inter) | (carriers - keep)
    return {"applied": True, "drop": drop, "dropped_with_unobserved_kinds": len(drop & masked),
            "intersections": {"kept": len(inter) - len(drop & inter), "of": len(inter)},
            "carriers": {"kept": len(carriers) - len(drop & carriers), "of": len(carriers)}}


def apply(trace: Path, out: Path) -> tuple[Path, dict]:
    """The focused trace written to `out` (or `trace` itself when the focus does not apply), and the record."""
    p = plan(trace)
    drop = p.pop("drop")
    if not p["applied"]:
        return trace, p
    n = 0
    with out.open("w", encoding="utf-8") as w:
        w.write('{"scenes":[')
        for s in _scenes(trace):
            s["structures"] = [x for x in s.get("structures") or [] if x.get("id") not in drop]
            w.write(("," if n else "") + json.dumps(s, separators=(",", ":"), allow_nan=False))
            n += 1
        w.write("]}")
    return out, p
