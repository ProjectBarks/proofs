# The least dimension for the orders of n x n distances is n-1

## 1. Statement

For points p_1, ..., p_n and q_1, ..., q_n of R^m, all 2n different, the distances |p_i - q_j| put the n^2 pairs (i,j) in an order, if no two of them are equal. Let R(K_{n,n}) be the least m such that every total order on the n^2 pairs arises in this way. This is the number R(G) of arXiv:2608.15853v3 for the complete bipartite graph G = K_{n,n}. General position is not part of that definition.

**Theorem.** R(K_{n,n}) = n-1 for every n >= 2.

This is the value asked for in Problem 6.4 of arXiv:2608.15853v3 ("For n >= 4, determine R(K_{n,n})"). It was first proved in a Diderot preprint of 26 November 2026, https://projectdiderot.com/papers/f5c51bac-07d1-4e1f-b9c0-6a3b1c949899. The condition n >= 2 is needed: for n = 1 there is only one order, but p_1 and q_1 must be different, so R(K_{1,1}) = 1 and not 0.

**The two halves.** The upper half, R(K_{n,n}) <= n-1, follows from the conjecture of arXiv:2304.05535v4 in the form proved in this project (all 2n points together in general position). The lower half, R(K_{n,n}) >= n-1, is a published theorem of V. H. Almendra-Hernandez and L. Martinez-Sandoval (Comput. Geom. 107, 2022, arXiv:2111.08895, Theorem 2 and Proposition 10). We use their order. Only the proof that it cannot occur is different here: they use Helly's theorem, we use an affine relation and a sum of signs.

## 2. Upper half: dimension n-1 is enough

Let d = n-1 >= 1. By the main theorem (`../../../proof.md`), every total order on the pairs is the order of the distances between points p_i and q_j of R^d such that all 2d+2 points are in general position: no d+1 of them, counted with their indices, lie on one hyperplane.

*These points are different.* Suppose two of them are equal. Add d-1 others; this is possible because 2d+2 >= d+1. Let x be the double point. The differences between the d-1 added points and x span a space of dimension at most d-1, so some vector a != 0 is orthogonal to all of them. Then <a, y> = <a, x> for all d+1 chosen points y. They lie on a hyperplane, a contradiction.

## 3. Lower half: no smaller dimension is enough

Let n >= 2 and count the indices cyclically, so n+1 means 1.

**The order.** In column j let the pairs increase cyclically from the diagonal:

    (j,j) < (j+1,j) < (j+2,j) < ... < (j-1,j).

Put the columns one after the other. This is a total order. We use only this property: (i,j) < (i+1,j) whenever i+1 != j.

**Claim.** If m <= n-2, no points p_i, q_j of R^m induce this order. (We do not even assume that the points are different.)

Proof. Suppose they do. Let D_ij = |p_i - q_j|^2 and A_ij = D_(i+1)j - D_ij. Then

    (1)  A_ij > 0 whenever i+1 != j, because squaring keeps the order of nonnegative numbers,
    (2)  sum_i A_ij = 0 for every j, because the sum goes once around the cycle.

*An affine relation.* The linear map from R^n to R^m x R that sends mu to (sum_j mu_j q_j, sum_j mu_j) has a kernel vector mu != 0, because n > m+1. For every i,

    sum_j mu_j D_ij = |p_i|^2 sum_j mu_j - 2 <p_i, sum_j mu_j q_j> + sum_j mu_j |q_j|^2 = sum_j mu_j |q_j|^2,

which does not depend on i. Hence

    (3)  sum_j mu_j A_ij = 0 for every i.

*A sum of signs.* Let s_j = 1 if mu_j > 0 and s_j = -1 otherwise. Consider

    T = sum_i sum_j mu_j (s_(i+1) - s_j) A_ij
      = sum_i s_(i+1) (sum_j mu_j A_ij) - sum_j mu_j s_j (sum_i A_ij) = 0    by (3) and (2).

But no term of T is positive. If i+1 = j, the term is 0. Otherwise A_ij > 0 by (1), and mu_j (s_(i+1) - s_j) <= 0: for mu_j > 0 we have s_j = 1 and s_(i+1) - 1 <= 0; for mu_j <= 0 we have s_j = -1 and s_(i+1) + 1 >= 0.

And one term is negative. The mu_j are not all 0 and have sum 0, so there are j and k with mu_j > 0 and mu_k < 0. Take i = k-1. Then i+1 = k != j, and the term is mu_j (-1 - 1) A_ij < 0. So T < 0, a contradiction. QED

So every m that is enough for all orders satisfies m >= n-1. With section 2, the least such m is n-1. QED

**Two variants.** The proof gives the same number n-1 if the 2n points need not be different, and also if all 2n points must be in general position: the lower half assumes neither, and the upper half gives both.

## 4. What Lean checks

- *Statement:* `Challenge.lean` in this folder (sha256 022dace2...). A separate, unpublished Lean check proves that it agrees with the paper's definition on the edges of the graph (`realizableIn_iff`, `R_eq`), that the least dimension for n = 1 is 1 (`isLeast_one`), and the step "general position implies different points" of section 2 (`injective_of_generalPosition`).
- *Main theorem of section 2:* `../../Solution.lean`, accepted by the project's checker.
- *Section 3:* a separate, unpublished Lean proof, accepted by the project's checker as a theorem of its own. It joins the claim (`no_cyclic`) and the order (`cyclic_order`).
- *The whole theorem:* `Solution.lean` in this folder. **Verdict of the checker: pass**, against `Challenge.lean` (022dace2...), with the standard axioms propext, Classical.choice and Quot.sound only, replay included. The same file proves the value n-1 for points in general position (`ExactDimension.isLeast_generalPosition`).
