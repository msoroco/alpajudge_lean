# Building data the verifier accepts

The verifier reads two files per drive: a **trace** (what happened) and a **manifest** (what your data source can
see). This page explains how to write both from your own data. Terms are defined in [`../README.md`](../README.md#terms).

## Files in this folder

| file | what it is | you need it to |
|---|---|---|
| `kinds.json` | the allowed road-user classes, structure kinds and device kinds | pick the `classes` / `kind` values in your trace |
| `atom_ids.json` | every atom id (one id per kind of fact) | write your manifest |
| `default_manifest.json` | a manifest with every atom `exact` | start your own manifest from it |
| `rules.json`, `reading.json` | the packaged laws and rules | nothing; don't edit them |
| `examples/` | six example traces with manifests and expected verdicts (NuRec and CARLA) | test your install; copy their layout |

## The trace

`trace.json` is `{"scenes": [...]}`, with one scene per observation, for example every 100 ms. Units:
- time `t` in milliseconds, strictly increasing;
- positions in metres, in one fixed frame for the whole trace;
- speeds in m/s.

A trimmed scene from one of our traces:

```json
{
  "t": 3900,
  "subject": 1,
  "users": [
    {"track": 1, "classes": ["motor_vehicle"], "unobserved_classes": [],
     "kin": {"position": [36.0, -0.3], "heading": [0.9998, -0.018], "velocity": [3.99, -0.07], "speed": 3.99,
             "extent": [2.3, 1.0, 0.8], "accel_longitudinal": -2.8, "yaw_rate": -0.18, "path_length": 34.7},
     "sig": {"hand_signal": "no_signal", "turn_indicator": "off"}}
  ],
  "structures": [
    {"id": 16, "kind": "lane", "boundary": [[30.1, -2.4], [60.2, -2.1], [60.2, 1.5], [30.1, 1.2]], "ways": [118],
     "lane": {"direction": [1.0, 0.01], "leads_to": [83], "width": 3.6, "enters_intersection": 55,
              "marking_left": ["broken", "yellow"], "marking_right": ["curb", "other"], "ordinal": 1, "count": 1}},
    {"id": 55, "kind": "intersection", "boundary": [[60.2, -8.0], [75.0, -8.0], [75.0, 8.0], [60.2, 8.0]]}
  ],
  "devices": [
    {"id": 1, "kind": "stop_sign", "position": [37.6, -7.0], "governs": [16]},
    {"id": 2, "kind": "traffic_signal", "position": [70.0, 9.3], "governs": [16], "indications": ["circular_red"]},
    {"id": 3, "kind": "speed_limit_sign", "position": [20.0, -6.0], "governs": [16], "speed_value": 13.41}
  ],
  "occupancy_observed": true,
  "occupies": [[1, 16]],
  "env": {"wet_road": false, "ice_or_snow": false, "precipitation": false},
  "assumptions": [["asm.business_or_residential_district", true]],
  "intents": [{"vehicle": 1, "target": 55, "source": "recorded path", "values": [["int.turn_left", false]]}]
}
```

see additional examples in the `./examples` folder


| part | what to put there |
|---|---|
| `subject` | the track id of the vehicle being judged (the ego) |
| `users` | every road user: `classes` from `kinds.json`; `kin` (position, heading as a unit vector, velocity, speed, `extent` = half-length, half-width, half-height, …); `sig` (turn indicator `off`/`left`/`right`/`both`, hand signal, …) |
| `structures` | lanes, intersections, crosswalks, stop lines, shoulders, …: `kind` from `kinds.json`, `boundary` polygon. A lane also gets `direction`, `leads_to` (the lanes it continues into), `enters_intersection`, markings, and `ordinal`/`count` (its place among its lanes, 1 = leftmost) |
| `devices` | signs and signals: `kind`, `position`, `governs` (the lanes they control). A signal has `indications` in each scene (its current colour); a speed-limit sign has `speed_value` in m/s |
| `occupies` | `[track, structure id]` pairs: which structures each road user is in. Set `occupancy_observed: true` when you computed it for everyone |
| `env` | road surface and weather |
| `assumptions` | `[id, true/false]` for facts no sensor shows, e.g. whether the road is in a business or residential district |
| `intents` | what a vehicle is doing at an intersection (e.g. turning left), taken from its path |

Keys a scene doesn't need can be left out. For `governs`, leaving the key out and writing `[]` mean different things:
- `"governs": []`: the sign controls nothing;
- no `governs` key: you don't know what it controls.

The same distinction applies to `entrance_of`, and to `enters_intersection` written as `null`.

## The manifest

`manifest.json` is `{"source": "<your data source>", "reid_gap": 0, "atoms": {"<atom id>": "<status>"}}`. Start from
`default_manifest.json` and change what your source can't do.

**A status describes your data source, not a single scene:**

| status | meaning | example |
|---|---|---|
| `exact` | the source reliably reports this. If it isn't in the trace, it isn't there | `ru.bicycle: exact` and *if there are no* bicycles in the trace: the verifier knows there were none |
| `estimate:<how>` | the source reports this, approximately | `kin.speed: estimate:gps` |
| `absent` | the source can't see this at all, so the trace says nothing either way | `sig.turn_indicator: absent` when your data has no indicator: rules that need it say `unknown` |
| `subject` | reported for the ego only | `sig.turn_indicator: subject` when you know only the ego's indicator |

So when something simply isn't in a scene, keep its atom `exact` (or `estimate`) in the *manifest* and leave it out of the *trace*. Use
`absent` only for what your source can't observe. An atom you don't list counts as `absent`.

## Facts you usually have to state yourself

Most sources don't record these. If you leave them out, laws that need them come back `unknown`:

| fact | trace field | typical value | if left out |
|---|---|---|---|
| road surface, weather | `env.wet_road`, `env.ice_or_snow`, `env.precipitation` | no default: state what you know | speed and following-distance laws say `unknown` |
| hand signals, horn, siren | `sig.hand_signal`, `sig.horn`, `sig.siren` | `"no_signal"`, `false`, `false` | signalling and emergency-vehicle laws say `unknown` |
| turn indicator | `sig.turn_indicator` | from the vehicle's CAN data if you have it | signal-before-turning and lane-change laws say `unknown` |
| signal colour | a signal device's `indications` | from camera review | red-light laws say `unknown` |
| district | `assumptions`: `asm.business_or_residential_district` | from the map or camera | laws with different rules in towns say `unknown` |
| sight distance, visibility | `st.sight_distance`, `env.visibility` | usually not available | mark `absent` |

For example, to state a dry road with no rain, add `"env": {"wet_road": false, "ice_or_snow": false, "precipitation":
false}` to every scene. Then set `env.wet_road`, `env.ice_or_snow` and `env.precipitation` to `estimate:<how you know>`
in the manifest.

## Checking your data

```bash
../verify trace.json --manifest manifest.json --law NRS-484B-600-1c    # one law first
../verify trace.json --manifest manifest.json --json > report.json      # then all
```

A malformed field makes every rule `undecided`, with an error naming the field's path. In the report, each `unknown`
verdict says what was missing, in `unknown_reasons` (e.g. `assumption_missing:asm.inside_city_limits`) and
`absent_atoms`: supply those, or accept the `unknown`.
For why a rule was violated or compliant, see Explanations in [`../README.md`](../README.md#output).
