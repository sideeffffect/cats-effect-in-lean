# Difftest of the Queue tryTakeN mirror (review batch 20, C6; 2026-12-14)

Source: own runs, track F.

- Op `qTryTakeN {q, n}` (`n = 0` means `None`), format v2. Generator: `q2_op` choice weight 1.5 (n from {0, 1, 2, 3}), and one final `qTryTakeN` in `tpl_queue2`.
- Smoke: `opcount.py --seeds 1 --n 400 --boost tpl_queue2=11 --ops qNew qTryTakeN qTryTake`: 400 of 400 agree, qTryTakeN in 323.
- Full: `opcount.py --seeds S --n 21000 --boost tpl_queue2=11 --ops qNew qTryTakeN qTryTake`, S = 11, 12, 13, three processes in parallel: 63,000 of 63,000 cases agree, 0 unsupported, 0 other. qTryTakeN in 50,469 agreeing cases (16,826 / 16,827 / 16,816 per seed). Time 2,580-3,010 s per seed at load about 6.
- No model bug found: every case agreed on the first run.
