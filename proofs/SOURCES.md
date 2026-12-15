# Sources and changes

Distributed under Apache-2.0. The accompanying LICENSE is the upstream license. No upstream checkout changes are required.

The starting point is [OurGoldbachProofs/fi-prime-plus-p6 at a12943ee69820f720a0f977bab0fc35298652552](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552). See its [original provenance](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/SOURCES.md) and [README](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/README.md) for historical attribution, including the upstream task solved by @wcwishson.

- [Ogp12SieveShift](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12SieveShift) contributes adapted parts of SsBasis, SsRough, SsLevel, SsPBound, SsPFixed, SsALift, SsSSums and SsASquare.
- [Ogp12SieveEven](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/tree/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12SieveEven) contributes adapted parts of SeSequence, SeRough, SeBudget, SeLinear, SeEarly, SePFixed, SeOmit, SeALate, SeSquare and SeFinish.
- [Ogp12FiPrimes/Integral.lean](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/blob/a12943ee69820f720a0f977bab0fc35298652552/Conjectures/Goldbach/Ogp12FiPrimes/Integral.lean) supplies the disk comparison used to prove a lower bound on a difference of masses.
- The fixed-prime switched penalty follows equation (1.16) of [OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, paper/main.tex, commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e](https://github.com/OurGoldbachProofs/fouvry-iwaniec-bv-and-artin/blob/c2efbcab55bc9a58e7d257318d7dfa0e8a12113e/paper/main.tex). The upstream SeFinish credits the squarefree penalty argument in `Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime`.

Rough80 modifies the sieve cutoffs, Richert weight, integral estimates and final count. WindowMass, WindowSwitch and WindowSieve adapt the estimates to a difference of two endpoints, keeping the ambient parameter fixed. Families80, Intervals80 and Balanced80 give the avoidance, selection, uniformity and midpoint arguments. The earlier [1/45 discussion comment](https://github.com/OurGoldbachProofs/fi-prime-plus-p6/discussions/6#discussioncomment-20412132) is independent of the new proof. No step imports its code.

The additional proofs and verification driver were developed using OpenAI Codex. The scope is a formal strengthening relative to the pinned repository. No claim of historical priority or external peer review is made.
