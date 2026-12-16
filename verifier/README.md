# traffic-verifier

Given a driving trace, report which formalized traffic laws it violates.

The package is self-contained: a Lean 4 project (the specification language, the formalized
rules, and a compiled checker) plus a small Python 3 command and API with no dependencies outside
the standard library. Nothing here formalizes law; the rules are fixed when the package is built.

## Overview

```mermaid
flowchart LR
  T[trace.json] --> N
  M[manifest.json] --> N
  N["normalize: unlisted atoms become absent"] --> I["intake (optional, CARLA only)"]
  I --> F["focus on the subject"]
  F --> C["check each rule (compiled Lean)"]
  C --> V["verdict per rule, then per law"]
  V --> R["report + explanations"]
```

You supply a trace and a manifest. To build them from your own data, see [`data/README.md`](data/README.md).

## Terms

| term | meaning |
|---|---|
| trace | the drive as data (json): a list of scenes |
| scene | one observation at time `t` (ms): road users, map structures, devices, environment |
| subject | the road user being judged, usually the ego vehicle (`subject` in each scene) |
| road user | a vehicle, pedestrian, cyclist, …, with a `track` id, classes, motion (`kin`) and signals (`sig`) |
| structure | a map region: lane, intersection, crosswalk, stop line, shoulder, … |
| device | a sign or signal, with what it governs |
| atom | one kind of fact the rules can read, e.g. `kin.speed`, `sig.turn_indicator`, `st.stop_line` (`data/atom_ids.json`) |
| manifest | a single file with a list of entries per atom stating what your data source can see (`exact` / `estimate:<how>` / `absent`). complements the trace file |
| `exact` / `estimate:<how>` / `absent` | the source reports it reliably / approximately / not at all. An `absent` atom makes rules that need it `unknown`; something that simply isn't in a scene is still `exact`, just left out of the trace |
| assumption | a stated fact no sensor gives, e.g. `asm.business_or_residential_district` |
| law, rule | a law (e.g. `NRS-484B-600-1c`) is checked by one or more rules (e.g. `NRS_484B_600_1c`) |
| grounding | one assignment of road users to a rule's roles, e.g. `veh=track 1` |
| verdict | `violated`, `undecided`, `unknown`, `compliant` or `not_applicable` (see Output) |
| normalize | the first step: atoms the manifest doesn't list are set to `absent`, and outdated class names are dropped |
| intake | optional: fill in what a known simulator never produces (see Intake, near the end) |
| checker | the program compiled from the Lean rules that checks one rule over the trace (built as `monitor`) |
| focus | on by default: before checking, drop the intersections and lanes that don't concern the subject, to save checker runtime. Turn it off (`--no-focus`) when using `--all-road-users`, since other road users' intersections may be dropped |

## Install and build

Requirements: Linux or macOS, `bash`, `curl`, `git`, Python 3.8+, about 2 GB of disk.

```bash
./install.sh
```

This installs elan, the Lean toolchain manager, into `~/.elan` if no `lake` is on the path. elan
then fetches the Lean version pinned in `lean/lean-toolchain`. Finally it builds the checker
(`lean/.lake/build/bin/monitor`). The first build takes a few minutes; later builds are cached.

After editing anything under `lean/`, rebuild with `cd lean && lake build monitor explain`. To check the build, run
`./verify --list`: it lists the packaged laws.

## Run

```bash
./verify TRACE.json --manifest MANIFEST.json
```

| option | meaning |
|---|---|
| `--manifest M` | the source's capability manifest; without it every atom is taken as observed |
| `--intake PROFILE` | optional, CARLA traces only so this likely won't be needed (see Intake section) |
| `--all-road-users` | judge every road user a rule can bind, not only the trace's subject (the ego); see Output |
| `--no-focus` | keep every intersection and carrier, not only those that concern the subject; see Focus. likely won't need this |
| `--law ID` / `--rule ID` | check only these laws or rules (repeatable) |
| `--timeout S` | seconds per rule (default 600); a rule past it is `undecided` |
| `--jobs N` | rules checked at once (default 2) |
| `--json` | print the full report as JSON |
| `--no-explain` | do not explain violations |
| `--explain-all` | also explain verdicts other than violations (see Explanations under Output) |
| `--list` | list the packaged laws and rules |
| `--no-normalize` | skip the normalize step (see Input) |

Exit status: `0` no law violated, `1` at least one law violated, `2` error. A run with exit
status `0` may still list undecided laws: those were not checked to the end (a trace that does not
decode, a manifest naming an unknown atom, a missing build).

Python API:

```python
import sys; sys.path.insert(0, "/path/to/traffic-verifier")
from traffic_verifier import verify
report = verify("trace.json", "manifest.json", timeout=600, jobs=2)
report["violated_laws"]            # e.g. ["NRS-484B-600-1e"]
report["undecided_laws"]           # laws whose rules passed the deadline
report["laws"]["NRS-484B-600-1e"]  # verdict, and per rule: groundings, violated intervals (ms)
report["partial_coverage_laws"]    # always empty for this package (see Coverage under Output)
report["not_covered_laws"]         # always empty for this package
```

## Input

- **trace.json**: `{"scenes": [...]}`, one scene per observation, in the Core trace format: road
  users with classes, kinematics and signals; road structures (lanes, intersections, crosswalks,
  stop lines, ...) with their geometry and attributes; devices; environment; occupancy. Time `t`
  is in milliseconds and strictly increasing.
- **manifest.json**: `{"source": ..., "reid_gap": 0, "atoms": {"<atom id>": "exact" |
  "estimate:<class>" | "absent" | "subject"}}`. It tells "the source looked and nothing was there"
  apart from "the source cannot see that": an `absent` atom is blanked before evaluation, so a rule
  that needs it says `unknown`, never `compliant`. `data/atom_ids.json` lists every atom id.

Before checking, the input is **normalized** (turn off with `--no-normalize`):
- every atom id the manifest doesn't list is set to `absent`;
- outdated road-user class names are dropped from `unobserved_classes`.

How to build both files: [`data/README.md`](data/README.md).

## Output

Per law, one verdict, joined from its rules (a law may be formalized as several rules), and per rule
from its groundings (one per assignment of road users to the rule's roles, e.g. `veh=track 35`).

Only the trace's subject (the ego, the scenes' `subject`) is judged by default: a rule's first role,
its subject, is bound to the ego alone, and the other road users enter only where the rule ranges
over them (for instance "every vehicle approaching from the opposite direction"). A trace whose
scenes name no subject is refused. `--all-road-users` (Python: `all_road_users=True`) binds the
subject role to every road user the rule admits, and takes about that many times longer.

| verdict | meaning |
|---|---|
| `violated` | at some observation the rule applied and its obligation failed |
| `undecided` | the rule did not finish within the deadline, or the checker failed |
| `unknown` | the outcome turns on something the trace does not supply (reasons are listed) |
| `compliant` | the rule applied and its obligation held throughout |
| `not_applicable` | the rule never applied |

The first verdict of this list that occurs wins. For a violation the report gives theyes
observation intervals, as `t` values of the trace.

**Coverage.** The verifier checks the 22 laws `./verify --list` names, using 28 rules: some laws are split into
several rules, and a law's verdict combines all of them. Each rule checks the conduct its law describes, within the
scope given in `data/reading.json`. Laws not in that list aren't checked. The report's `partial_coverage_laws` and
`not_covered_laws` fields are always empty for this package.

**Explanations.** For each violated rule (up to two road users per rule), the report explains the first violated
moment. It breaks the rule into its parts and shows the value of each, with numbers for every comparison that failed.
Where a limit depends on something the trace doesn't give (e.g. wet or dry road), both possible values are shown, and
the rule counts as violated only if it fails in both cases. For example:

```
NRS-484B-600-1a      VIOLATED        Basic rule (1)(a)
    NRS_484B_600_1a        violated        49.7 s
        veh=track 33: violated at t=5.15–32.00 s
          why, at t=5.15 s:
          ...
              lane = region 1:
                false: implies
                  true: (condition) rel_occupies(veh=track 33, lane=region 1)
                  false: kin_speed(veh=track 33) = 28.453  ≤  14.892 or 28.292 (by case: ...)
```
*In the example, the car is in lane 1 (true), and its speed of 28.45 m/s is above the limit, so the rule fails*

To explain every verdict, not only violations, add `--explain-all`. For each road user, the report then also shows:
- for a compliant rule: the moment the car came closest to breaking it;
- for a rule that never applied: the moment it came closest to applying, which shows the condition that was missing.

To ask about one rule, one road user and one time, run the explainer directly:

```
lean/.lake/build/bin/explain --manifest M --reading data/reading.json --rule NRS_484B_600_1a --bind veh=1 --at 5150 TRACE
```

Add `--json` for machine-readable output, or `--values` to list every number the rule compares.

## Options:

### Focus on the subject (default)

**Why:** rules about intersections and turns check every intersection and every pair of lanes, at every scene. On a
large map this can take longer than the timeout. So before checking, the verifier removes the parts of the map
the subject never gets near.

**What is kept:**
- the intersections the subject is in or drives into;
- every lane or roadway some road user is in;
- the lanes leading into a kept intersection, and the lanes they lead to, turns included;
- the lanes next to everything kept.

All road users, devices and other structures (crosswalks, stop lines, …) are always kept.

**When it is skipped:** focus decides from which lanes each road user is in. If a scene doesn't name the subject, or
doesn't mark that occupancy as complete (`occupancy_observed`), the whole trace is used.

The report's `focus` field says what was kept, or why focus was skipped. Use `--no-focus` (Python: `focus=False`) to
keep the whole map, for example with `--all-road-users`, where other road users' intersections matter too.

### Intake (optional, CARLA only)

A manifest marks what a source can't see as `absent`, and rules that need it then say `unknown`. Some sources, such as
the CARLA scene-graph generator, simply never produce certain things, such as horns or hand signals.
An intake profile states that: "this source never produces X, so X isn't there". Those rules can then
decide.

```bash
./verify TRACE.json --manifest MANIFEST.json --intake carla
```

The `carla` profile:
- treats every road-user class, structure kind and device kind its manifest marks `absent` as not present (also
  `st.ramp_lane`);
- gives every road user no hand signal, horn, siren, compression brake, open door or warning lamp, and not disabled,
  unless the trace says otherwise; gives every device empty `governs_sidewalk`, `governs_parking_space` and
  `governs_crossing`;
- copies two CARLA assumption names to the names the rules read:
  - `asm.way_within_business_or_residential_district` becomes `asm.business_or_residential_district`;
  - `asm.way_outside_business_district` becomes `asm.outside_business_district`.

It never fills in measured values (gear, engine, time of day, occupant count, mass, rider posture, curvature, grade,
sight distance), so rules that need them stay `unknown`.

**Safeguards:**
- It is opt-in.
- The report's `intake` block lists what was changed.
- A trace that contains a class its manifest says the source can't produce is refused.
- `./verify --list` names the profiles.

**Which data needs it:** only CARLA scene-graph traces. Traces built as in [`data/README.md`](data/README.md) state
their own defaults in the trace (e.g. `"hand_signal": "no_signal"`), so they don't need an intake.

## Limits

- **Run time grows with the rule.** A rule reading one quantity (a speed cap) takes about 16 ms
  per observation; one reading road regions and sight distance about 85 ms; a rule that nests
  quantifiers over intersections, carriers and markings can take minutes per observation on a
  map with dozens of regions. Use `--timeout`; such a rule reports `undecided`.
- **Memory grows with the trace.** Each rule's checker holds the decoded trace: about 2 GB for
  1,600 observations of a simple scene, 11 GB for 4,500. Lower `--jobs` for long traces.
- **Explaining costs more than checking.** The explainer evaluates each part of the rule it walks
  separately, and each such evaluation recomputes the parts below it, so an explanation of a rule
  with deep quantifier nesting costs a large multiple of checking it. Every call is bounded by
  `--timeout`; an explanation that does not finish says so in the report.
- **Only the packaged laws are checked.** `./verify --list` names them, and the rules left out.
