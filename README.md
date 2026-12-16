# AlpaJudge + Lean verifier

Three ways to judge a driving sample:

| judge | accepts a sample when |
|---|---|
| verifier | no formalized traffic law is violated in the 6.4 s after t0 |
| AlpaJudge-RF | `hard_overall >= 0.5` |
| combined | `combined >= THRESHOLD`, with `combined = 0` if a hard-veto law is violated in the window, else `overall - W × (soft laws violated)` |

Combined settings (in `combined/combine.py`): `W = 0.25` per soft-law violation, `THRESHOLD = 0.698`. The threshold
maximises balanced accuracy on our 151 NuRec samples (recall 0.41, TNR 0.96, vs 0.45 and 0.85 at 0.5). It was tuned on
the same samples it was measured on, so expect lower on new data.
Soft laws: NRS-484B-127-1/2/3, 600-1a/c/e, 223-1b, 413-2; every other law is a hard veto.

## Verifier

Needs Python 3.8+, bash, curl, git. Install once (Lean toolchain + monitor build, ~2 GB):

```bash
cd verifier && ./install.sh && cd ..
python verifier/run.py TRACE.json --manifest MANIFEST.json --timeout 120 --jobs 4 --no-explain --json > verdicts.json
```

How to build traces and manifests from your own data: [`verifier/data/README.md`](verifier/data/README.md).
How the verifier works: [`verifier/README.md`](verifier/README.md).

## AlpaJudge-RF

Needs a CUDA GPU (~5 GB) and [AlpaJudge](https://github.com/NVlabs/alpajudge); weights download from
[`nvidia/alpajudge`](https://huggingface.co/nvidia/alpajudge).

```bash
pip install git+https://github.com/NVlabs/alpajudge.git
python alpajudge/score.py samples.jsonl scores.jsonl
```

Sample format: top of `alpajudge/score.py`.

## Combined

```bash
python combined/combine.py scores.jsonl verdicts.jsonl combined.jsonl
```

`verdicts.jsonl` has one line per sample: `{"sample_id", "verdicts": "path/to/verdicts.json", "t0_ms"}`.
