"""Score samples with AlpaJudge-RF (one GPU).

  python alpajudge/score.py samples.jsonl scores.jsonl

samples.jsonl, one sample per line:
  {"sample_id": "...",
   "frames": {"front_wide": [3 image paths], "front_tele": [3 image paths]},   # at t0-1.0, t0-0.5, t0 s, oldest first
   "meta_actions": {"history_text": "...", "future_text": "..."},
   "rationale": {"text": "..."}}
An image path may point into a zip archive as "archive.zip:member.jpg".
scores.jsonl gets one line per sample with AlpaJudge's scores (overall, hard_overall, subscores, ...).
A rerun skips samples already scored.
"""
import dataclasses
import io
import json
import sys
import zipfile
from pathlib import Path

import numpy as np
import torch
from PIL import Image
from alpajudge.reference_free import load_reference_free, score_reference_free


def image(path):
    if '.zip:' in path:
        archive, member = path.split('.zip:')
        with zipfile.ZipFile(archive + '.zip') as z:
            return Image.open(io.BytesIO(z.read(member))).convert('RGB')
    return Image.open(path).convert('RGB')


def frames(paths):
    """[3, C, H, W] uint8, oldest first."""
    return torch.from_numpy(np.stack([np.asarray(image(p)) for p in paths])).permute(0, 3, 1, 2).contiguous()


samples, out = Path(sys.argv[1]), Path(sys.argv[2])
done = {json.loads(l)['sample_id'] for l in out.read_text().splitlines()} if out.exists() else set()
model, processor = load_reference_free()   # nvidia/alpajudge, reference-free, from Hugging Face
with out.open('a') as f:
    for s in map(json.loads, samples.read_text().splitlines()):
        if s['sample_id'] in done:
            continue
        scores = score_reference_free(model, processor,
                                      front_wide_frames=frames(s['frames']['front_wide']),
                                      front_tele_frames=frames(s['frames']['front_tele']),
                                      meta_action_history=s['meta_actions']['history_text'],
                                      meta_action_future=s['meta_actions']['future_text'],
                                      rationale=s['rationale']['text'])
        f.write(json.dumps({'sample_id': s['sample_id'], **dataclasses.asdict(scores)}) + '\n')
        f.flush()
        print(s['sample_id'], round(scores.overall, 3), flush=True)
