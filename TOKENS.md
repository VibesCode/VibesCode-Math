# What each result cost to find

Figures come from the usage records of the Claude sessions that worked on each result. They are measured, not estimated. The first figures were read on 2026-11-27 at about 08:15 UTC; a row is read again when a result is added to it, and the time of each later reading is given in the row.

- **Tokens processed** counts every token the models read or wrote. Most of it is the working context, which is read again at each step (and mostly served from cache). **Output tokens** are the tokens the models wrote, reasoning included.
- Each figure covers the whole working session or sessions for that result. That includes dead ends, failed attempts, literature and novelty checks, and the Lean and program work.
- Each figure leaves out the shared work below, which served all results together. It also leaves out runs on a separate local machine, whose usage was not recorded here. Computer time spent on searches and solvers is not tokens and is not counted.

## Per result

| Result | Total processed | Output | By model: processed (output) | Note |
| --- | --- | --- | --- | --- |
| Tangent sum, explicit n₀ = 5 | 45.6M | 490k | Opus 5.5 39.1M (287k out); Sonnet 5.5 5.3M (90k out); Haiku 5.5 0.7M (87k out); Fable 5.2 0.6M (25k out) | two working sessions |
| Erdős 707 (Mueller's sets) | 20.8M | 251k | Opus 5.5 18.3M (170k out); Sonnet 5.5 2.0M (25k out); Haiku 5.5 0.5M (55k out) |  |
| Huber's Sidon problem, s(16), s(17), s(18) | 19.4M | 85k | Opus 5.5 17.8M (57k out); Sonnet 5.5 1.6M (24k out); Haiku 5.5 0.1M (4k out) | one session, all three values; read 2026-11-27 at 18:13 UTC |
| Crystal uniqueness (partial) | 51.9M | 538k | Opus 5.5 43.4M (343k out); Sonnet 5.5 7.8M (154k out); Haiku 5.5 0.8M (42k out) | two working sessions |
| OEIS A135508 | 11.0M | 80k | Opus 5.5 9.5M (61k out); Sonnet 5.5 1.4M (9k out); Haiku 5.5 0.1M (11k out) |  |
| OEIS A245212 | 8.3M | 67k | Opus 5.5 7.6M (56k out); Sonnet 5.5 0.7M (6k out); Haiku 5.5 0.1M (5k out) |  |
| OEIS A120121–A120123 and A058627 | 14.5M | 164k | Opus 5.5 11.9M (87k out); Sonnet 5.5 2.6M (73k out); Haiku 5.5 <0.1M (4k out) | one session did both; not separable |
| OEIS A379397–A379400 | 5.0M | 56k | Opus 5.5 3.4M (25k out); Sonnet 5.5 1.4M (17k out); Haiku 5.5 0.2M (13k out) |  |
| OEIS A066494 / A066516 | 8.0M | 114k | Opus 5.5 5.3M (48k out); Sonnet 5.5 2.5M (44k out); Haiku 5.5 0.3M (22k out) |  |
| Sorting networks, Van Voorhis's recurrence | 13.2M | 141k | Opus 5.5 10.9M (86k out); Sonnet 5.5 1.8M (21k out); Haiku 5.5 0.4M (34k out) |  |
| Covering arrays CA(179; 3, 39, 4) and CA(216; 3, 11, 5) | 26.9M | 155k | Opus 5.5 25.3M (111k out); Sonnet 5.5 0.9M (14k out); Haiku 5.5 0.7M (30k out) | one session found both; not separable; read 2026-11-27 at 13:44 UTC |
| OEIS A226472, A073614, A392801, A262783, A224241 and Oxley's conjecture (k = 16, 20, 24) | 114.3M | 879k | Opus 5.5 63.2M (277k out); Sonnet 5.5 48.0M (349k out); Haiku 5.5 3.1M (253k out) | one session found all five results, and also worked on other problems with no result here; whole session up to the time of reading, not separable; read 2026-11-30 at 09:10 UTC (latest result 2026-11-30 09:01 UTC) |
| Sun's p + 2^x + k·2^y, k = 47 | 24.7M | 122k | Opus 5.5 21.2M (92k out); Sonnet 5.5 3.3M (24k out); Haiku 5.5 0.2M (5k out) | whole working session, which also tested other OEIS claims with no result here; read 2026-11-27 at 22:56 UTC |
| OEIS A263546, A263076 and A153022 | 30.5M | 94k | Opus 5.5 30.5M (94k out) | one session found all three, and also scanned other entries with no result here; whole session, not separable; read 2026-11-28 at 08:59 UTC |
| Erdős 261(ii), n ≤ 10^6 | 17.5M | 95k | Opus 5.5 15.3M (69k out); Sonnet 5.5 2.1M (21k out); Haiku 5.5 0.1M (5k out) | whole working session, which may include other work; read 2026-11-27 at 19:29 UTC |
| Erdős 686, rows of four | 6.8M | 36k | Opus 5.5 6.6M (36k out); Sonnet 5.5 0.2M (1k out) | whole working session; read 2026-11-29 at 15:09 UTC |
| Erdős 686 and 677 search bounds | 13.0M | 87k | Opus 5.5 10.9M (70k out); Sonnet 5.5 2.1M (16k out); Haiku 5.5 <0.1M (1k out) | whole working session, which may include other work; read 2026-11-28 at 19:21 UTC |
| Erdős 938, 137 (k = 4, 5), 931, 913 and 425 | 43.6M | 208k | Opus 5.5 37.5M (152k out); Sonnet 5.5 6.0M (50k out); Haiku 5.5 0.1M (5k out) | one session found all five, made the 137 and 913 certificates, and also worked on other problems; whole session up to the time of reading; read 2026-11-30 at 13:55 UTC (latest result 2026-11-30 13:46 UTC); the separate check of the 425 upper bounds ran in another session and is part of the shared rechecking work |
| Erdős 686 least square, 1056 (k ≤ 16), 340, 1148, 1141, 389 and 313 | 83.6M | 355k | Opus 5.5 79.5M (316k out); Sonnet 5.5 4.0M (34k out); Haiku 5.5 0.1M (5k out) | one session proved all seven (1056 in two steps) and also worked on other problems; whole session up to the time of reading; read 2026-11-30 at 10:05 UTC (latest result 2026-11-30 09:46 UTC) |

## Shared work, not split between results

| Shared work | Total processed | Output | By model: processed (output) | Read |
| --- | --- | --- | --- | --- |
| Independent rechecking of every result | 208.0M | 1,069k | Opus 5.5 186.6M (597k out); Sonnet 5.5 19.9M (231k out); Haiku 5.5 1.5M (240k out) | whole session, 2026-12-01 at 01:32 UTC; includes rechecks of results that did not pass |
| Searching for and screening problems (three sessions) | 145.7M | 1,598k | Opus 5.5 66.9M (251k out); Sonnet 5.5 68.0M (575k out); Haiku 5.5 10.7M (772k out) | 2026-11-27 at 08:15 UTC; later screening was done inside the sessions listed per result |
| Preparing and checking this repository | 255.8M | 877k | Opus 5.5 240.1M (671k out); Sonnet 5.5 15.0M (104k out); Haiku 5.5 0.7M (102k out) | whole session, 2026-11-30 at 16:35 UTC; includes the publish-time novelty checks and rebuilding every proof before each push |

Coordinating the work across sessions also used tokens (Claude Mythos 5.2). Its usage record was not kept in full, so it is **not recorded** here.

From now on, each new result gets its figure when it is added.
