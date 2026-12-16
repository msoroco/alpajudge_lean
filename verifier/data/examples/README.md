# Example traces

Six ready-made inputs: a legal and an illegal drive for each of three laws. Use them to check your install, or as
models when you build your own traces (see [`../README.md`](../README.md)).

| folder | source | law | drive | expected verdict on that law |
|---|---|---|---|---|
| `nurec-speed-limit-legal` | real recording (NuRec) | NRS-484B-600-1c, posted speed limit | the recorded drive | `compliant` |
| `nurec-speed-limit-illegal` | the same recording, edited | NRS-484B-600-1c | sped up above the limit | `violated` |
| `carla-one-way-legal` | CARLA simulation | NRS-484B-220-1, one-way road | drives the signposted direction | `compliant` |
| `carla-one-way-illegal` | CARLA simulation | NRS-484B-220-1 | drives against it | `violated` |
| `carla-red-light-legal` | CARLA simulation | NRS-484B-307-6a, steady red light | enters before the light turns red | `compliant` |
| `carla-red-light-illegal` | CARLA simulation | NRS-484B-307-6a | enters on red | `violated` |

Each folder has:
- `trace.json`: the drive;
- `manifest.json`: what the source can see;
- `expected.json`: the verdict for every law from our run (`target_law`, `target_verdict`, `verdicts`).

## Run

From the repository root:

```bash
python verifier/run.py verifier/data/examples/nurec-speed-limit-illegal/trace.json \
  --manifest verifier/data/examples/nurec-speed-limit-illegal/manifest.json --timeout 150 --jobs 8
python verifier/run.py verifier/data/examples/carla-one-way-illegal/trace.json \
  --manifest verifier/data/examples/carla-one-way-illegal/manifest.json --intake carla --timeout 150 --jobs 8
```

Add `--json` and compare each law's `verdict` with `expected.json`. The CARLA traces are run with `--intake carla`
(see Intake in [`../../README.md`](../../README.md)).

## What to expect

- **The target law** gives the verdict in the table. No law comes out `undecided`.
- **Some other laws are `unknown`,** because the source doesn't record a fact they need:
  - NuRec: 3 laws (113-2, 223-1b, 407): no crosswalk, lane-marking or road-crest data;
  - CARLA one-way: 1 law (600-1a): no ice/snow or visibility data;
  - CARLA red light: 4 laws (113-2, 400-2a, 413-2, 600-1a).

  The report's `unknown_reasons` say which fact is missing.
- **The NuRec traces are judged on a window.** The trace starts before the action, for history. In our benchmark
  only the 6.4 s from t0 count: `window_ms` in `expected.json`, 6.36–12.76 s.
  - Inside the window, only the illegal drive violates a law, and only 600-1c.
  - Over the whole trace, both drives also show 413-2 and 600-1a violated before t0. That's why `expected.json`
    lists them.
