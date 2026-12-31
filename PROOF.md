# Structure of the proof

This note describes the Lean proof in `RankedDistances/` and `Solution.lean`. It follows the proof step by step and needs no knowledge of Lean. Names in code font are Lean declarations. Unless stated otherwise they live in the namespace `RankedDistances.Proof`; the three theorems and their definitions live in `RankedDistances`, and the checks on the definitions in `RankedDistances.Sanity`. Formulas are written in plain text: R^d is Euclidean d-space, |x| the Euclidean norm and ⟨x, y⟩ the inner product.

## 1. Statements

**Definition** (`GeneralPosition`). Points x_1, ..., x_m of R^d are in *general position* if no d+1 of them (chosen by different indices) lie on one hyperplane {y : ⟨a,y⟩ = b}, a != 0. Equivalently, every d+1 of them are affinely independent (`Sanity.gp_iff_affineIndependent`).

**Theorem A** (`realizable_generalPosition`). Let d >= 1 and let < be any total order on the set of pairs (i,j), 0 <= i,j <= d. Then there are points p_0, ..., p_d and q_0, ..., q_d in R^d such that all 2d+2 points together are in general position and, for all i,j,k,l,

    |p_i - q_j| < |p_k - q_l|   exactly when   (i,j) < (k,l).

This is the conjecture in the last sentence of Section 5 of G. L. Maldonado, M. Raggi and E. Roldán-Pensado, arXiv:2304.05535v4: "we conjecture that all permutations of [d+1] x [d+1] can be realized in R^d". Their introduction asks for P and Q in general position, explained there for one set P as: no d+1 elements from P lie on the same hyperplane. This can be read for P and for Q separately, or for the union. Theorem A proves it for the union, which implies the separate reading (`Sanity.gp_separate`). That different pairs have different distances follows from the order being total (`Sanity.distances_differ`).

**Theorem B** (`realizable_uniqueDistances`). In Theorem A the points can be chosen so that, in addition, two different pairs of different points, taken from all 2d+2 points, never have the same distance (`UniqueDistances`).

The abstract of arXiv:2304.05535v4 speaks of sets X and Y "such that every pair of points in X ∪ Y defines a unique distance". The definition in the text of the paper, which the conjecture uses, asks this only for the pairs in P x Q. Theorem A follows the definition, and Theorem B covers the wider reading.

**Theorem C** (`isLeast_realizesAll`). For points p_1, ..., p_n and q_1, ..., q_n of R^m, all 2n different, the distances |p_i - q_j| put the n^2 pairs (i,j) in an order, if no two of them are equal. Let R(K_{n,n}) be the least m such that every total order on the n^2 pairs arises in this way (`RealizesAll n m`). Then R(K_{n,n}) = n-1 for every n >= 2.

This is the number R(G) of arXiv:2608.15853v3 for the complete bipartite graph G = K_{n,n} (`Sanity.realizableIn_iff`, `Sanity.R_eq`). General position is not part of that definition. Theorem C answers Problem 6.4 of that paper ("For n >= 4, determine R(K_{n,n})"). The condition n >= 2 is needed: for n = 1 there is only one order, but p_1 and q_1 must be different, so R(K_{1,1}) = 1 and not 0 (`Sanity.isLeast_one`).

The upper half R(K_{n,n}) <= n-1 follows from Theorem A. The lower half R(K_{n,n}) >= n-1 is a published theorem of V. H. Almendra-Hernández and L. Martínez-Sandoval (Comput. Geom. 107, 2022; Theorem 2 and Proposition 10 of arXiv:2111.08895v2).

| Module | Content | Sections |
|---|---|---|
| `Basic.lean` | Orders on matrices, property G | 2 |
| `Construction.lean` | First-order lemma; property G gives points | 3, 4 |
| `Step.lean` | From n to n+1 | 5 |
| `Four.lean` | The case n = 4 | 6 |
| `Two.lean`, `Three.lean` | The cases n = 2 and n = 3 | 7, 8 |
| `Assembly.lean` | Every order is realizable | 2, 6, 10 |
| `Perturbation.lean` | General position | 9 |
| `AllDistances.lean` | All distances different | 11 |
| `LowerBound.lean` | The lower bound | 13 |
| `ExactDimension.lean` | Theorem A and both halves of Theorem C | 10, 12, 13 |

## 2. Language and plan

n = d+1 is the number of rows and of columns. Give the cell (i,j) its rank in the order. This is a real n x n matrix M with different entries (`exists_matrix`, `Inj`). Two matrices have *the same order* if M_ij < M_kl holds exactly when N_ij < N_kl (`SameOrd`). M is *realizable in R^d* if the distances |p_i - q_j| of some points of R^d have the order of M (`Realizable`). This depends only on the order of M (`Realizable.of_sameOrd`). Exchanging the p_i and the q_j transposes M, so M is realizable exactly when its transpose is (`Realizable.of_tr`).

**Definition** (`G2`). A real matrix M has property **G** if there are a vector l (one entry for each row), a sign w_j = +1 or -1 for each column, and two numbers c(+), c(-) with
- sum_i l_i = 0, and no l_i is 0,
- at least two positive and at least two negative l_i,
- sum_i l_i M_ij = c(w_j) for every column j.

An order is *good* if some matrix N in this order, or its transpose, has property G (`Good`).

Plan: G gives points (section 4). Every order with n = 4 is good (section 6). Good for n gives good for n+1 (section 5). n = 2 and n = 3 are done directly (sections 7 and 8). Section 9 adds general position and section 10 completes Theorem A. Section 11 proves Theorem B, and sections 12 and 13 prove Theorem C.

## 3. First-order lemma

**Lemma 1** (`realizable_of_first_order`; repeated as `Three.realizable_of_first_order`). Let E be a Euclidean space of dimension d, M a matrix with different entries, P_i, P'_i, Q_j, Q'_j in E and c a number with

    |P_i - Q_j|^2 = c   and   ⟨P_i - Q_j, P'_i - Q'_j⟩ = M_ij   for all i,j.

Then M is realizable in R^d.

Proof. For e > 0 the points P_i + e P'_i and Q_j + e Q'_j have squared distance c + 2e M_ij + e^2 |P'_i - Q'_j|^2. If M_ij < M_kl, the difference of the squared distances for (k,l) and (i,j) is e (2(M_kl - M_ij) + e r) with a fixed number r, hence positive for all small e > 0. There are finitely many pairs of cells, so one e serves for all. As the entries of M are different, the order of the distances is exactly the order of M. Identify E with R^d.

## 4. Property G gives points

**Proposition 2** (`realizable_of_G2`). If an n x n matrix M with different entries has property G, then M is realizable in R^(n-1).

Proof. Let K be the set of rows with l_i > 0 and L the set with l_i < 0; k = |K| >= 2, m = |L| >= 2, k + m = n. Divide l, c(+), c(-) by a positive number so that the sum of l over K is 1; then the sum over L is -1. Put t_i = |l_i|.

In Lean (`g2_core`, `g2_abstract`) the letters differ: t_i is `lam i`, a_i is `g i`, f is `t`, h is `θ false`, P_i is `U i`, H_j is `h j` and sigma_j is `sigma j`.

*The points.* Let e_i be the standard basis of R^n and

    s = sum_K sqrt(t_i) e_i,    s' = sum_L sqrt(t_i) e_i,
    a_i = e_i / sqrt(t_i) - s  (i in K),    a_i = e_i / sqrt(t_i) - s'  (i in L).

s and s' are orthogonal unit vectors. Direct computation gives, for i,j both in K or both in L,

    ⟨a_i, a_j⟩ = (1/t_i if i = j, else 0) - 1,     sum_K t_i a_i = 0,     sum_L t_i a_i = 0,

and a_i is orthogonal to a_j if i is in K and j in L. All a_i are orthogonal to s and s'. So all a_i and the unit vector f = (s + s')/sqrt 2 lie in E = the orthogonal complement of s - s', of dimension n-1, and f is orthogonal to all a_i. Lemma 1 is applied in E (`realizable_of_first_order_orth`).

Let h = sqrt((k-1)/(m-1)) > 0, u_i = a_i on K, u_i = h a_i on L, and

    z = (1/2) sum_K (1 - k t_i) a_i + (h/2) sum_L (1 - m t_i) a_i.

For i in K: 2⟨a_i, z⟩ = (1 - k t_i)/t_i - sum_K (1 - k t_j) = 1/t_i - k, so |u_i|^2 - 2⟨u_i, z⟩ = (1/t_i - 1) - (1/t_i - k) = k-1. For i in L in the same way h^2 (1/t_i - 1) - h^2 (1/t_i - m) = h^2 (m-1) = k-1. Therefore |u_i - z|^2 = r^2 with the same r^2 = k - 1 + |z|^2 > 0 for all i. Put

    P_i = u_i - z,     Q_j = w_j f.

P_i is orthogonal to f, so |P_i - Q_j|^2 = r^2 + 1 for all i,j.

*The directions.* Choose vectors A, B with sum l_i A_i = c(+) and sum l_i B_i = c(-) (for example A_i = c(+) on K and A_i = 0 on L, and likewise for B). Put rho = (A+B)/2, xi = (B-A)/2. Then rho - w xi is A for w = +1 and B for w = -1. So for each column j the vector y_i = rho_i - w_j xi_i - M_ij satisfies sum_i l_i y_i = 0, that is, sum_K t_i y_i = sum_L t_i y_i; call this number g_j. Put

    H_j = sum_K t_i y_i a_i + (1/h) sum_L t_i y_i a_i.

The scalar products above give ⟨u_i, H_j⟩ = y_i - g_j for all i, in K and in L. With sigma_j = -(g_j + ⟨z, H_j⟩) put

    P'_i = (rho_i / r^2) P_i + xi_i f,     Q'_j = H_j + w_j sigma_j f.

Then, because P_i and H_j are orthogonal to f,

    ⟨P_i - Q_j, P'_i - Q'_j⟩ = rho_i - ⟨u_i - z, H_j⟩ - w_j xi_i + sigma_j
                             = rho_i - w_j xi_i - y_i + (g_j + ⟨z, H_j⟩ + sigma_j) = M_ij.

Lemma 1 with c = r^2 + 1 finishes the proof.

## 5. From n to n+1

**Proposition 3** (`good_succ`, with `good_step` and `step`). If every order for n x n is good, then every order for (n+1) x (n+1) is good.

Proof. Let M be an (n+1) x (n+1) matrix with different entries and (a,b) the place of its smallest entry. Delete row a and column b. The rest has a matrix N in the same order such that N or its transpose has property G. If it is the transpose, exchange rows and columns everywhere. So let N have property G with l, w, c.

*Extension.* The map that sends each entry of M in the old part to the entry of N in the same cell is strictly increasing on a finite set of numbers, so it extends to a strictly increasing map of R to R (`exists_strictMono_ext`). Applied to the new row and the new column it gives numbers A_j (cell (a,j), j != b) and B_i (cell (i,b), i != a) such that N, A, B together have the order of M on all cells but (a,b).

*One small change.* Let i0, i1 be two different rows with l_i0, l_i1 > 0, and v = c(+) - sum_i l_i B_i. If v = 0, change B_i0 by a very small nonzero number. The order stays, and now v != 0.

*The new data.* For x > 0 let e = -v x and
- l_a = e, the entry of row i1 is l_i1 - e, all other l_i stay,
- in row i0 replace N_(i0,j) by N_(i0,j) - e (A_j - N_(i1,j)) / l_i0, for each old column j; all other N_ij, A_j, B_i stay,
- the new column gets the sign +; the entry of the cell (a,b) is z = (c(+) - sum_(i != a) (new l_i) B_i) / e.

*Check.* The sum of the new l is 0. In an old column j the sum is sum_i l_i N_ij - e N_(i1,j) - e (A_j - N_(i1,j)) + e A_j = c(w_j). (The rows i0 and i1 are different, so the two changes do not meet.) In column b the sum is c(+) by the choice of z.

For x -> 0 the new l_i with i != a tend to the old ones, so for small x they keep their signs; l_a is not 0. So no entry is 0 and there are still two positive and two negative ones. The new entries tend to the old ones, so for small x the order on all cells but (a,b) stays. And z = v/e + B_i1 = -1/x + B_i1 tends to minus infinity, so for small x it is smaller than all other entries. Hence for small x > 0 the new matrix has the order of M and property G.

## 6. n = 4

**Proposition 4** (`good_four`). Every order for 4 x 4 is good. The other names in sections 6.1 to 6.4 live in the subnamespace `Four`.

### 6.1 A sign test

For four points (x_i, y_i) in the plane let D(i,j,k) = (x_j - x_i)(y_k - y_i) - (y_j - y_i)(x_k - x_i) and

    L(x,y) = ( D(1,2,3), -D(0,2,3), D(0,1,3), -D(0,1,2) ).

In Lean D is `ar`, and `TwoTwo` says that L has two positive and two negative entries.

These are the signed 3 x 3 minors of the matrix with rows 1, x, y. So always sum L_i = 0, sum L_i x_i = 0, sum L_i y_i = 0.

Let (a,b), (c,d) be two pairs of columns, either disjoint or with exactly one common column (`Pairs`, where the common column is written as b = d). For a matrix N take x_i = N_ia - N_ib and y_i = N_ic - N_id. *If L(x,y) has two positive and two negative entries, N has property G with l = L(x,y)* (`g2_of_twoTwo`). Indeed sum l_i N_ia = sum l_i N_ib and sum l_i N_ic = sum l_i N_id. If the pairs are disjoint, columns a, b get the sign + and c, d the sign -. If they have a common column, the three columns get + and the fourth gets -.

### 6.2 Small integer matrices are enough

**Lemma 5** (`good_of_ok`, with `typeII` and `typeI`). Let M be a 4 x 4 matrix with different entries and W an integer matrix that is weakly increasing along the order: M_ij < M_kl implies W_ij <= W_kl. Suppose that for W or its transpose there are two pairs of columns as above such that
- (type II) L(x,y) has two positive and two negative entries, or
- (type I) y_i = 0 for all i (columns c and d of W agree), and the x_i form two equal pairs with two different values (`Split`).

Then the order of M is good.

Proof. Let N_ij = 2^(rank of the cell (i,j)). For each e > 0 the matrix W + eN has the order of M. *Type II:* L depends continuously on e and has the right signs at e = 0, so also for small e > 0. *Type I:* The vector y of W + eN is e y(N), and L(x, e y(N)) = e L(x, y(N)). For e -> 0, x tends to x(W), and L(x(W), y(N)) has, if for example x_0 = x_1 and x_2 = x_3, the entries

    g (y_3 - y_2),  -g (y_3 - y_2),  g (y_0 - y_1),  -g (y_0 - y_1),     g = x_2 - x_0 != 0,  y = y(N);

the other two pairings are similar. The numbers y_i(N) = N_ic - N_id are different for different i, because two different pairs of different powers of 2 have different sums (`pow_pairs`). So there are two positive and two negative entries, also for small e > 0. Use 6.1 for W + eN or its transpose.

### 6.3 The finite checks

Call two cells *in line* if they share a row or a column. Permuting rows or columns and transposing does not change whether an order is good (`good_perm`). Rows and columns are numbered 0 to 3 here. In each step W is 0 on all cells that are not named, so W is weakly increasing along the order.

1. *The two largest cells are in line.* W = 1 on them. Check for all 96 ordered pairs of different cells in line that W satisfies Lemma 5 (`check2`).
2. *They are not in line, but the third largest cell is in line with one of them.* Permute so that the two largest are (0,0), (1,1). W = 1 on the three cells. Check for the 10 possible third cells (`check3`).
3. *The same for the smallest cells*, with W = -1 in place of 1. Same lists.
4. *Otherwise* the three largest cells are pairwise not in line, and neither are the three smallest. Permute so that the three largest are (0,0), (1,1), (2,2). There are 318 ordered triples of smallest cells (53 sets). Check for each: W = 1 on the three largest and -1 on the three smallest satisfies Lemma 5; or, for each possible fourth smallest cell, one of the two matrices with 0 or with 1 on the three largest and -1 on the four smallest does (`check6`).

Lean evaluates these checks completely, by its kernel (`decide +kernel`). Its test `Ok` tries a fixed list of column pairs: for type II the three disjoint pairings and four choices with a common column (`optII`), and for type I the three disjoint pairings and all twelve choices with a common column, each in both orders (`optI`). The second alternative in step 4 is needed only for two of the 53 sets, {(0,1),(1,2),(2,0)} and its transpose.

### 6.4 The same checks by hand

Up to symmetry only 13 matrices W remain. Here rows and columns are numbered 1 to 4. "Points: rows" means W itself with pairs of columns, "points: columns" means the transpose, so pairs of rows. For steps 1 to 3 (for the smallest cells change the sign of W):

| W = 1 on | Points | Pairs (a,b), (c,d) | x | y |
|---|---|---|---|---|
| (1,1) (1,2) | columns | (1,2), (3,4) | 1,1,0,0 | 0,0,0,0 |
| (1,1) (1,2) (2,1) | rows | (1,3), (4,3) | 1,1,0,0 | 0,0,0,0 |
| (1,1) (1,2) (2,3) | columns | (1,3), (4,3) | 1,1,0,0 | 0,0,0,0 |

In step 4, W = 1 on (1,1), (2,2), (3,3). Up to permutations of 1, 2, 3 and transposition there are 8 sets of three smallest cells. For seven of them (L up to a positive factor):

| W = -1 on | Points | Pairs | L |
|---|---|---|---|
| (1,2) (2,1) (3,4) | columns | (1,2), (3,4) | -1, -1, 1, 1 |
| (1,2) (2,1) (4,4) | rows | (1,3), (2,4) | 1, 3, -2, -2 |
| (1,2) (2,3) (3,4) | rows | (2,1), (4,1) | -1, -2, 1, 2 |
| (1,2) (2,3) (4,4) | rows | (1,3), (2,4) | -1, 3, 2, -4 |
| (1,2) (2,4) (4,1) | rows | (1,2), (3,4) | -1, -3, 3, 1 |
| (1,2) (2,4) (4,3) | rows | (1,2), (3,4) | -2, -4, 5, 1 |
| (1,2) (3,4) (4,3) | rows | (1,2), (3,4) | -1, -2, 1, 2 |

The eighth set is (1,2), (2,3), (3,1). Its 6 symmetries carry the fourth smallest cell to one of three places. W = g on (1,1), (2,2), (3,3) and -1 on the four smallest:

| Fourth smallest | g | Points | Pairs | L |
|---|---|---|---|---|
| (1,3) | 0 | rows | (1,2), (3,4) | -1, 1, -1, 1 |
| (1,4) | 1 | columns | (1,4), (2,3) | -1, 5, 2, -6 |
| (4,4) | 0 | rows | (1,2), (3,4) | -1, 1, -1, 1 |

Every row can be checked by hand. The Lean proof does not use this reduction by symmetry; it checks all cases of 6.3 directly. The separate exact program `code/check_tables.py` recomputes the tables, the counts in 6.3 and the completeness of the lists. The Lean proof does not depend on it.

**Corollary 6** (`good_all` and the last case of `realizable_all`). For n >= 4 every order is good (induction from n = 4 with Proposition 3), so by Proposition 2, used for N or its transpose, every order on n x n occurs in R^(n-1).

## 7. n = 2: points on a line

**Proposition 7** (`realizable_two`, with `two_aux` for the three cases in the table). Every order for 2 x 2 occurs in R^1.

Proof. Permute rows and columns so that the smallest cell is (0,0), and transpose if necessary so that (0,1) comes before (1,0). Three places remain for the cell (1,1):

| Order | p | q | distances 00, 01, 10, 11 |
|---|---|---|---|
| 00 < 11 < 01 < 10 | 0, 3 | 0, 2 | 0, 2, 3, 1 |
| 00 < 01 < 11 < 10 | 0, 3 | 0, 1 | 0, 1, 3, 2 |
| 00 < 01 < 10 < 11 | 1, 3 | 1, 0 | 0, 1, 2, 3 |

## 8. n = 3: points in the plane

The result of this section is `realizable_three`: every order for 3 x 3 occurs in R^2. The other names in this section live in the subnamespace `Three`. Rows and columns are numbered 0, 1, 2.

### 8.1 Two constructions

**Lemma 8** (opposite cells; `realizable_of_extreme'`, `realizable_of_extreme`, `realizable_of_minor`). If in some 2 x 2 minor (rows i != k, columns j != l) the largest and the smallest of the four cells are opposite to each other, then the order occurs in R^2.

Proof. Permute so that M_00 is the largest and M_11 the smallest of the four. Let b = max(M_01, M_10). The number b is less than M_00 and less than M_01 + M_10 - M_11. So there is a strictly increasing map that fixes all numbers <= b, is linear above b, and sends M_00 to M_01 + M_10 - M_11. Apply it to all entries. This gives a matrix N in the same order with N_00 + N_11 = N_01 + N_10. Let u = (1, 1, -1) and

    A = (N_00, N_10, 0),  B = (N_02, N_12, N_22),  C = (0, N_01 - N_00, 0),  D = (N_20, N_21, 0),
    P_i = (u_i, 0),   P'_i = ( u_i (A_i + B_i)/2, (B_i - A_i)/2 ),
    Q_j = (0, u_j),   Q'_j = ( (D_j - C_j)/2, u_j (C_j + D_j)/2 ).

Then |P_i - Q_j|^2 = 2, and ⟨P_i - Q_j, P'_i - Q'_j⟩ is A_i + C_j, B_i + C_j, A_i + D_j or B_i + D_j for (u_i, u_j) = (1,1), (1,-1), (-1,1), (-1,-1). In all nine cells this is N_ij; the equation for N is used in the cell (1,1). Lemma 1 finishes the proof.

For a 3 x 3 matrix W let v(W) be the cross product of the vectors (column 1 - column 0) and (column 2 - column 0); in Lean this is `L W`. Say that W has the *triangle property* (`Tri`) if each |v_i| is strictly less than the sum of the other two.

**Lemma 9** (triangle; `realizable_of_weak` and `realizable_of_tri`). Let W be a matrix that is weakly increasing along the order, such that W or its transpose has the triangle property. Then the order occurs in R^2.

Proof. Transpose if necessary. For small e > 0 the matrix N = W + eM has the order of M, and it still has the triangle property, because v is continuous. Let (a, b, c) = v(N). By the property none of them is 0. The vector is orthogonal to the column differences, so g = a N_0j + b N_1j + c N_2j does not depend on j. Let x = (c^2 - a^2 - b^2)/(2ab). Then

    4 a^2 b^2 (1 - x^2) = (|a|+|b|+|c|)(|a|+|b|-|c|)(|a|+|c|-|b|)(|b|+|c|-|a|) > 0.

Let y = sqrt(1 - x^2) > 0 and

    P_0 = (1, 0),   P_1 = (x, y),   P_2 = -(a P_0 + b P_1)/c.

These are unit vectors (for P_2: |a P_0 + b P_1|^2 = a^2 + b^2 + 2abx = c^2) and a P_0 + b P_1 + c P_2 = 0. Put

    P'_0 = P'_1 = 0,   P'_2 = (g/c) P_2,   Q_j = 0,   Q'_j = ( -N_0j, (x N_0j - N_1j)/y ).

Then |P_i - Q_j| = 1. Also -⟨P_0, Q'_j⟩ = N_0j and -⟨P_1, Q'_j⟩ = N_1j, and in row 2 the value is g/c + ⟨a P_0 + b P_1, Q'_j⟩/c = (g - a N_0j - b N_1j)/c = N_2j. Lemma 1 finishes the proof.

### 8.2 The finite search

Permute so that the largest cell is (0,0). Build the order from the largest cell down. A state is the list of the n largest cells in their order (here n counts known cells). A state is *closed* if one of these holds:
1. There is a 2 x 2 minor for which the known cells already show that the largest and the smallest cell are opposite: the opposite cells are a and d, the other two b and b'; a comes before b and b', and both come before d. The cell d may be unknown, because unknown cells come after all known ones. Lemma 8 applies to every order that begins with this state.
2. n >= 3, and for some s with 0 <= s < n and some t in {1, 2} the matrix W with the value t + 1 on the first s cells, 1 on the other known cells and 0 on the unknown cells has the triangle property, or its transpose has. Such a W is weakly increasing along every order that begins with this state, so Lemma 9 applies.

If a state is not closed, go on with every choice of the next cell. *The search ends with all states closed.* So every 3 x 3 order occurs in R^2. In Lean the two tests are `leafF` and `leafW`, the search is `check`, `check_all` evaluates it completely in the kernel (`decide +kernel`), and `check_sound` shows that a successful search covers every order.

The separate program `code/check_three.py`, on which the Lean proof does not depend, makes the same search in exact integers: 1337 states. Of the 1052 closed ones, 792 close by Lemma 8. The other 260 close by Lemma 9: 104 only with W itself, 104 only with the transpose, 52 with both. At most 7 cells are ever needed. Of all 9! = 362880 orders, 2304 have no minor as in Lemma 8; they are the ones that really need Lemma 9.

## 9. General position

**Proposition 10** (`general_position`, with `eventually_general` and `noPlane_of_det`). If M has different entries and is realizable in R^d, then it is realizable by points p_i, q_j that are in general position, all together.

Proof. Let x_s (s = 1, ..., m) be all the points p_i, q_j. Choose different real numbers v_s and y_s = (v_s, v_s^2, ..., v_s^d). For real t put x_s(t) = x_s + t (y_s - x_s). For d+1 indices s let D(t) be the determinant of the (d+1) x (d+1) matrix with rows (1, x_s(t)). It is a polynomial in t, and D(1) is a Vandermonde determinant of different numbers, so D(1) != 0. So D is not the zero polynomial and has finitely many zeros. If D(t) != 0, the d+1 points are not on a hyperplane: ⟨a, x_s(t)⟩ = b for these s means that the matrix kills the vector (-b, a), so a = 0. There are finitely many choices of d+1 indices. So for all but finitely many t the points x_s(t) are in general position. For t near 0 all strict inequalities between the distances |p_i - q_j| stay. Take t != 0 small.

## 10. End of the proof of Theorem A

Let d >= 1 and let an order on the cells be given. Take the matrix M of ranks (`exists_matrix`). M is realizable in R^d (`realizable_all`): by section 7 for d = 1, by section 8 for d = 2, by Corollary 6 for d >= 3. Proposition 10 gives general position. The order of the distances is the order of M, which is the given order (`ExactDimension.upper`, which is the proof of `realizable_generalPosition`).

## 11. Theorem B: all distances different

`AllDistances.general_position_unique` replaces Proposition 10. The other names in this section live in the same subnamespace.

Number the 2d+2 points x_0, x_1, ... of a configuration with the given order (sections 3 to 8). As in Proposition 10, move each x_s on the line x_s(t) = x_s + t (y_s - x_s) to a point of the moment curve, now y_s = (v_s, v_s^2, ..., v_s^d) with v_s = 2^s (`pt`).

*The y_s have different distances* (`gap`, `dist_pt_lt`, `dist_pt_inj`). Let i > j and a > b be two different pairs. Exchange them if necessary, so that a < i, or a = i and j < b. In coordinate k the differences are 2^(ki) - 2^(kj) and 2^(ka) - 2^(kb), both positive. The second one is smaller:
- If a < i, it is less than 2^(ka) <= 2^(k(i-1)) <= 2^(ki) - 2^(k(i-1)) <= 2^(ki) - 2^(kj).
- If a = i and j < b, then 2^(kj) < 2^(kb).

This holds in every coordinate, and d >= 1, so |y_a - y_b| < |y_i - y_j|.

*Small t* (`eventually_dist_ne`, `eventually_general`). For two different pairs, |x_s(t) - x_u(t)|^2 - |x_a(t) - x_b(t)|^2 is a polynomial in t. It is not 0 at t = 1, so it has finitely many zeros. There are finitely many pairs. The v_s are different, so Proposition 10 still gives general position for all but finitely many t. For t near 0 the order of the |p_i - q_j| stays. Take a small t != 0 that avoids all these zeros.

## 12. Theorem C, upper half: dimension n-1 is enough

Let d = n-1 >= 1. By Theorem A (`ExactDimension.upper`), every total order on the pairs is the order of the distances between points p_i and q_j of R^d such that all 2d+2 points are in general position: no d+1 of them, counted with their indices, lie on one hyperplane.

*These points are different* (`ExactDimension.injective_of_generalPosition`). Suppose two of them are equal. Add d-1 others; this is possible because 2d+2 >= d+1. Let x be the double point. The differences between the d-1 added points and x span a space of dimension at most d-1, so some vector a != 0 is orthogonal to all of them. Then ⟨a, y⟩ = ⟨a, x⟩ for all d+1 chosen points y. They lie on a hyperplane, a contradiction.

## 13. Theorem C, lower half: no smaller dimension is enough

Unless qualified, the names in this section live in the subnamespace `LowerBound`. We use the cyclic order of Almendra-Hernández and Martínez-Sandoval (Proposition 10 of arXiv:2111.08895v2). Only the proof that it cannot occur is different here: they use Helly's theorem, we use an affine relation and a sum of signs. Their construction is given for n >= 3; the argument below also covers n = 2.

Let n >= 2 and count the indices cyclically, so n+1 means 1.

**The order** (`cyclic_order`). In column j let the pairs increase cyclically from the diagonal:

    (j,j) < (j+1,j) < (j+2,j) < ... < (j-1,j).

Put the columns one after the other. This is a total order. We use only this property: (i,j) < (i+1,j) whenever i+1 != j.

**Claim** (`no_cyclic`). If m <= n-2, no points p_i, q_j of R^m induce this order. (We do not even assume that the points are different.)

Proof. Suppose they do. Let D_ij = |p_i - q_j|^2 and A_ij = D_(i+1)j - D_ij. Then

    (1)  A_ij > 0 whenever i+1 != j, because squaring keeps the order of nonnegative numbers,
    (2)  sum_i A_ij = 0 for every j, because the sum goes once around the cycle.

*An affine relation.* The linear map from R^n to R^m x R that sends mu to (sum_j mu_j q_j, sum_j mu_j) has a kernel vector mu != 0, because n > m+1. For every i,

    sum_j mu_j D_ij = |p_i|^2 sum_j mu_j - 2 ⟨p_i, sum_j mu_j q_j⟩ + sum_j mu_j |q_j|^2 = sum_j mu_j |q_j|^2,

which does not depend on i. Hence

    (3)  sum_j mu_j A_ij = 0 for every i.

*A sum of signs.* Let s_j = 1 if mu_j > 0 and s_j = -1 otherwise. Consider

    T = sum_i sum_j mu_j (s_(i+1) - s_j) A_ij
      = sum_i s_(i+1) (sum_j mu_j A_ij) - sum_j mu_j s_j (sum_i A_ij) = 0    by (3) and (2).

But no term of T is positive. If i+1 = j, the term is 0. Otherwise A_ij > 0 by (1), and mu_j (s_(i+1) - s_j) <= 0: for mu_j > 0 we have s_j = 1 and s_(i+1) - 1 <= 0; for mu_j <= 0 we have s_j = -1 and s_(i+1) + 1 >= 0.

And one term is negative. The mu_j are not all 0 and have sum 0, so there are j and k with mu_j > 0 and mu_k < 0. Take i = k-1. Then i+1 = k != j, and the term is mu_j (-1 - 1) A_ij < 0. So T < 0, a contradiction.

So every m that is enough for all orders satisfies m >= n-1 (`lower_bound`, `ExactDimension.le_of_all`). With section 12, the least such m is n-1.

**A variant.** The same argument gives n-1 also if all 2n points must be in general position (`ExactDimension.isLeast_generalPosition`, which is outside the compared theorems).

## 14. Credit

The lower bound and its cyclic order are due to Almendra-Hernández and Martínez-Sandoval. The configuration of section 4, with one group on a sphere and the other at two poles on the orthogonal axis, is of the kind known as a Lenz construction. Wu and Peng (Zenodo, doi:10.5281/zenodo.24710694, 1 December 2026) earlier realized at least 98.878% of the orders for n = 4 with a similar first-order perturbation of points on a circle and at two poles. Their convexity criterion corresponds to the type II test of Lemma 5 with disjoint pairs. The proof and its Lean formalization were produced by AI agents and first presented publicly in an earlier write-up by the same project; see [README.md](README.md) for details and references.

Copyright 2026 Brandon Barker. Apache License 2.0.
