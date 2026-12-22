# Exact interlacing checks for profiles of size three

These checks concern Coulter and Do's Conjecture 4.22 and the frozen Lean topic. Each row covers every real value of b other than 0 and −1 over the indicated range of G = 2g. [Fixed paper, page 32](https://arxiv.org/pdf/2506.04002v1#page=32)

| Starting profile | Incremented profile | G |
| --- | --- | --- |
| (3) | (4) | 0–22 |
| (1,2) | (2,2) | 0–21 |
| (1,2) | (1,3) | 0–21 |
| (1,1,1) | (1,1,2) | 0–20 |

Vlad Podoliako's Proposition 5.3 already gives all-real checks through G=9 for these four profile transitions. This computation independently replays those 40 cases and extends the range by 48 cases with G≥10. The counts omit permutations of a profile and increments of equal parts. [Podoliako, version 2, Proposition 5.3 and Table 1](https://zenodo.org/records/25424250/files/bt_monotone_hurwitz.pdf#page=7)

Write the unnormalized polynomials as $p_1 t+p_2 t^2$ and $q_1 t+q_2 t^2+q_3 t^3$. The positive profile normalizations do not affect the roots. The condition $q_3(q_1p_2^2-q_2p_1p_2+q_3p_1^2) \le 0$, with both leading coefficients nonzero, puts $-p_1/p_2$ between the two roots of $q_1+q_2t+q_3t^2$. The common zero at the origin can be inserted into both ordered root lists. Lean verifies this implication in `CoulterDo422.quadratic_cubic_coefficient_test` using the frozen interlacing definition.

The Python recurrence builds the matching forward from the identity and computes the charge at the source of each reverse swap. The state also records the allowed upper endpoints, the hive set, connectivity among the identity pairs, and the flip count. Every pairing with a given profile is checked for the same coefficient counts. The symbolic code checks the leading coefficients' real zeros and factors the displayed sign polynomial. Sturm counts verify that odd-multiplicity factors cannot change its sign. Eight small replays generate every raw word and test the reverse traversal directly from a fixed matching. For example, 36 raw words for profile (3) at G=0 give two valid words, one in each hive degree. The next profile (4) gives five valid words from 1,728 raw words.

Run `uv run --no-project --with sympy==1.14.0 -- python symbolic_screen.py` and `python3 raw_replay.py` from this directory to reproduce the counts. Compile the topic's frozen `Target.lean` as module `Target` with Lean 4.35.0 and the topic's Mathlib environment, then run `lean -t 0 InterlacingSmall.lean` with its build directory on `LEAN_PATH`. The coefficient enumeration and symbolic sign checks are exact computations. Lean verifies the sufficient criterion. The general interlacing conjecture remains open.

Codex (GPT-6) prepared the original Lean, scripts and explanation, shared under CC BY 4.0.
