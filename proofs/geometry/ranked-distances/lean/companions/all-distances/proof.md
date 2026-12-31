# All distances different

This adds one condition to the theorem in `../../../proof.md`. The result below is proved in Lean.

**Why.** The abstract of Maldonado, Raggi, Roldan-Pensado (arXiv:2304.05535v4) speaks of sets X and Y "such that every pair of points in X ∪ Y defines a unique distance". The definition in the text of the paper, which the conjecture uses, asks this only for the pairs in P x Q. The main target follows the definition. A reader of the abstract may want different distances inside P and inside Q too.

**Theorem.** Let d >= 1 and let < be any total order on the pairs (i,j), 0 <= i,j <= d. Then there are points p_0, ..., p_d and q_0, ..., q_d in R^d such that
- all 2d+2 points together are in general position,
- |p_i - q_j| < |p_k - q_l| exactly when (i,j) < (k,l),
- two different pairs of different points, taken from all 2d+2 points, never have the same distance.

**Proof.** Number the 2d+2 points x_0, x_1, ... of a configuration with the given order (sections 3 to 8 of `../../../proof.md`). As in Proposition 10 there, move each x_s on the line x_s(t) = x_s + t (y_s - x_s) to a point of the moment curve, now y_s = (v_s, v_s^2, ..., v_s^d) with v_s = 2^s.

*The y_s have different distances.* Let i > j and a > b be two different pairs. Exchange them if necessary, so that a < i, or a = i and j < b. In coordinate k the differences are 2^(ki) - 2^(kj) and 2^(ka) - 2^(kb), both positive. The second one is smaller:
- If a < i, it is less than 2^(ka) <= 2^(k(i-1)) <= 2^(ki) - 2^(k(i-1)) <= 2^(ki) - 2^(kj).
- If a = i and j < b, then 2^(kj) < 2^(kb).

This holds in every coordinate, and d >= 1, so |y_a - y_b| < |y_i - y_j|.

*Small t.* For two different pairs, |x_s(t) - x_u(t)|^2 - |x_a(t) - x_b(t)|^2 is a polynomial in t. It is not 0 at t = 1, so it has finitely many zeros. There are finitely many pairs. The v_s are different, so Proposition 10 still gives general position for all but finitely many t. For t near 0 the order of the |p_i - q_j| stays. Take a small t != 0 that avoids all these zeros. QED

**What Lean checks.** `Challenge.lean` is the main target with the extra condition `UniqueDistances (Sum.elim p q)`; the order and general position are word for word the same. `Solution.lean` is the main solution with a new general-position step (`BDO.general_position_unique`). The Lean checker accepts it: axioms propext, Classical.choice, Quot.sound, with kernel replay.
