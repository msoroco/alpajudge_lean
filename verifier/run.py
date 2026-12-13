"""Run the verifier, keeping the map regions the trace's intents and facts refer to (focus would drop them).

  python verifier/run.py TRACE.json --manifest MANIFEST.json --timeout 120 --jobs 4 --no-explain --json > verdicts.json
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from traffic_verifier import focus
from traffic_verifier.cli import main

plan = focus.plan


def keep_references(trace):
    result = plan(trace)
    if not result["applied"] or not result["drop"]:
        return result
    referenced = set()
    for scene in focus._scenes(trace):
        referenced.update(r["target"] for r in scene.get("intents", ()))
        for fact in scene.get("facts", ()):
            referenced.update(fact.get("regions") or ())
    restored = result["drop"] & referenced
    if restored:
        regions = {r["id"]: r for scene in focus._scenes(trace) for r in scene.get("structures", ()) if r["id"] in restored}
        intersections = sum(r["kind"] == "intersection" for r in regions.values())
        result["intersections"]["kept"] += intersections
        result["carriers"]["kept"] += len(regions) - intersections
        result["dropped_with_unobserved_kinds"] -= sum(bool(r.get("unobserved_kinds")) for r in regions.values())
        result["kept_referenced_regions"] = sorted(restored)
        result["drop"].difference_update(restored)
    return result


focus.plan = keep_references
sys.exit(main())
