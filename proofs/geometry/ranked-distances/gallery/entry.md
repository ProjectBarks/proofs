---
title: Every ranking of distances, in one dimension less
short: Ranked distances
topic: Geometry
importance: 60.5
source: >-
  Maldonado, Raggi and Roldán-Pensado, [Total orders realizable as the distances between two sets of points](https://arxiv.org/abs/2304.05535), last sentence of Section 5. Also Problem 6.4 of a [2026 paper](https://arxiv.org/abs/2608.15853) by these authors and Martínez-Sandoval
checked: Three Lean 4 proofs, one for each row of the table, all passed an audit by five AI reviewers. For three points per group this page lists fewer cases than the Lean proof. A separate program checked that list
---

Yes. Take two groups of $n\ge2$ points and rank all $n^2$ distances from one group to the other in any way you like. Some placement of the points in $\gold{n-1}$ dimensions has exactly this ranking. It was already known that some rankings need at least $n-1$ dimensions, so this is the exact answer. An [earlier proof](https://projectdiderot.com/papers/f5c51bac-07d1-4e1f-b9c0-6a3b1c949899) by other AI agents appeared in November 2026. This is a different proof, checked in Lean.

## Background

Put three shops and three houses on a map and measure the way from each house to each shop. Sort the nine distances from shortest to longest. This gives a *ranking* of the nine pairs.

Now go in the other direction. Somebody hands you a ranking, and you must place the points so that it comes out. A ranking can ask for a lot at once, because moving one point changes many distances. More dimensions give more freedom. So each kind of network has a number: the least dimension in which every ranking of its links can occur as a ranking of lengths.

Questions like this come up when only comparisons are known, such as "this pair is more alike than that pair", and one wants to draw the items as points.

## Question

What is this number for two groups of $n$ points each, when only distances between the groups count? Víctor Almendra-Hernández and Leonardo Martínez-Sandoval proved that it is either $n-1$ or $n$ and asked which one. Their paper appeared in 2022.

In 2023 Gerardo Maldonado, Miguel Raggi and Edgardo Roldán-Pensado settled all cases in which the two groups have different sizes. They left equal sizes open and, in a May 2024 revision, conjectured that $n-1$ is always enough. A computer search had confirmed this for $n=3$. In 2026 the question was still listed as open for every $n\ge4$. Are $n-1$ dimensions always enough?

## Proof

<!-- scene: Ranking distances -->

### Part | The claim

### Definition | Tables

Let $n\ge2$. An *order* is a total order $\prec$ on the pairs $(i,j)$ with $1\le i,j\le n$. A real $n\times n$ matrix $M$ *has* this order if $M_{ij}<M_{kl}$ holds exactly when $(i,j)\prec(k,l)$. The entries are then different. An order is *realizable in $\mathbb R^d$* if the matrix of the distances $|\blue{p_i}-\gold{q_j}|$ has it, for some points $\blue{p_1},\dots,\blue{p_n},\gold{q_1},\dots,\gold{q_n}$ of $\mathbb R^d$.

Renaming rows or columns does not matter. Transposing $M$ exchanges the $\blue{p_i}$ and the $\gold{q_j}$, so it does not matter either.

<!-- scene: Raggi and Roldán-Pensado conjectured .. This video shows a -->

### Theorem

Every order is realizable in $\mathbb R^{\gold{n-1}}$, by $2n$ points such that no $n$ of them lie on one hyperplane and all distances between any two of the $2n$ points are different. If $m\le n-2$, some order is not realizable in $\mathbb R^m$.

<!-- scene: The plan is to .. If the nudges are -->

### Part | From a balanced matrix to points

For $n\ge4$ we start from points whose distances are all equal and move them slightly. Whether this works depends on a linear condition on a matrix, which we call being balanced. We check that condition for $n=4$ and pass it on to larger $n$. The cases $n=2$ and $n=3$ are done directly.

<!-- scene: From now on, read .. The proof actually measures -->

### Lemma | Small moves

Let $P_i,P_i',Q_j,Q_j'$ be vectors in $\mathbb R^d$ and $c$ a number with
$$|P_i-Q_j|^2=c,\qquad\langle P_i-Q_j,\;P_i'-Q_j'\rangle=M_{ij}\qquad\text{for all }i,j,$$
where the entries of $M$ are different. Then the order of $M$ is realizable in $\mathbb R^d$.

#### Proof
For $\varepsilon>0$ take $\blue{p_i}=P_i+\varepsilon P_i'$ and $\gold{q_j}=Q_j+\varepsilon Q_j'$. Then
$$|\blue{p_i}-\gold{q_j}|^2=c+2\varepsilon M_{ij}+\varepsilon^2|P_i'-Q_j'|^2.$$
For small $\varepsilon$ the middle term decides every comparison.

<!-- scene: To see it, let .. So the first two -->

### Definition | Balanced

A matrix $M$ is *balanced* if there are weights $\ell_1,\dots,\ell_n$ for the rows, a sign $w_j=\pm1$ for each column and two numbers $c_+,c_-$ such that

- (i) $\sum_i\ell_i=0$, no $\ell_i$ is $0$, at least two are positive and at least two are negative;
- (ii) $\sum_i\ell_iM_{ij}$ is $\teal{c_+}$ for every column with $w_j=1$ and $\red{c_-}$ for every column with $w_j=-1$.

An order is *good* if a matrix that has it, or the transpose of such a matrix, is balanced. If an order is good, so is the reversed order, because $-M$ is balanced when $M$ is.

<!-- scene: So how do we .. I'll call those two -->

### Lemma | Sphere and poles

Every good order is realizable in $\mathbb R^{n-1}$.

#### Proof
Let $M$ be balanced, let $K$ be the set of rows with $\ell_i>0$ and $K'$ the set with $\ell_i<0$, with $k\ge2$ and $k'\ge2$ elements. Scale $\ell$, $\teal{c_+}$ and $\red{c_-}$ by one positive factor so that $\ell$ sums to $1$ over $K$ and to $-1$ over $K'$, and let $t_i=|\ell_i|$.

<!-- scene: The same idea works .. That shared center is -->

*The sphere.* Let $e_i$ be the unit vectors of $\mathbb R^n$, $s=\sum_K\sqrt{t_i}\,e_i$ and $s'=\sum_{K'}\sqrt{t_i}\,e_i$. These are orthogonal unit vectors. Put $a_i=e_i/\sqrt{t_i}-s$ for $i\in K$ and $a_i=e_i/\sqrt{t_i}-s'$ for $i\in K'$. Then

- $\langle a_i,a_j\rangle=\tfrac1{t_i}[i=j]-1$ if $i,j$ are in the same set, and $0$ otherwise;
- $\sum_Kt_ia_i=0$ and $\sum_{K'}t_ia_i=0$;
- all $a_i$ and the unit vector $f=(s+s')/\sqrt2$ lie in the space orthogonal to $s-s'$. It has dimension $\gold{n-1}$. And $f$ is orthogonal to all $a_i$.

Let $h=\sqrt{(k-1)/(k'-1)}$, let $u_i=a_i$ on $K$ and $u_i=h\,a_i$ on $K'$, and
$$z=\tfrac12\sum_K(1-kt_i)\,a_i+\tfrac h2\sum_{K'}(1-k't_i)\,a_i.$$
For $i\in K$ we get $2\langle a_i,z\rangle=\frac1{t_i}-k$, so $|u_i|^2-2\langle u_i,z\rangle=k-1$. For $i\in K'$ the same expression is $h^2(k'-1)=k-1$. So all $u_i$ have the same distance $r>0$ from $z$, with $r^2=k-1+|z|^2$. Put
$$P_i=u_i-z,\qquad Q_j=w_jf.$$
Then $|P_i-Q_j|^2=r^2+1$ for all $i,j$: the $P_i$ lie on a sphere and the $Q_j$ at two poles.

<!-- scene: Take one gold point .. That's three controls for -->

*The moves.* Choose vectors $\rho,\xi\in\mathbb R^n$ such that $\sum_i\ell_i(\rho_i-w\,\xi_i)$ is $\teal{c_+}$ for $w=1$ and $\red{c_-}$ for $w=-1$. This is possible because no $\ell_i$ is $0$. For a column $j$ let $y_i=\rho_i-w_j\xi_i-M_{ij}$. By (ii), $\sum_i\ell_iy_i=0$, so $\sum_Kt_iy_i=\sum_{K'}t_iy_i$. Call this number $g_j$ and let
$$H_j=\sum_Kt_iy_ia_i+\tfrac1h\sum_{K'}t_iy_ia_i.$$
The products above give $\langle u_i,H_j\rangle=y_i-g_j$ for every $i$. Now put
$$P_i'=\tfrac{\rho_i}{r^2}P_i+\xi_if,\qquad Q_j'=H_j-w_j\bigl(g_j+\langle z,H_j\rangle\bigr)f.$$
Since $f$ is orthogonal to $P_i$ and $H_j$,
$$\begin{aligned}\langle P_i-Q_j,P_i'-Q_j'\rangle&=\rho_i-\langle u_i-z,H_j\rangle-w_j\xi_i-g_j-\langle z,H_j\rangle\\&=\rho_i-w_j\xi_i-y_i=M_{ij}.\end{aligned}$$
Lemma 1 finishes the proof. For the transpose of $M$, exchange the two groups.

<!-- scene: For bigger groups, it .. Repeating that step carries -->

### Part | All sizes from four on

### Lemma | One more

If all orders of size $n$ are good, so are all orders of size $n+1$.

#### Proof
Take an order of size $n+1$. Rename so that its smallest pair is $(n+1,n+1)$. The rest, without the last row and column, is good. So some balanced matrix $N$, with weights $\ell$, signs $w$ and sums $c_+,c_-$, has its order or the transposed one. In the second case transpose the whole order. Choose a matrix with the full order and stretch its entries by an increasing map so that they agree with $N$ in the old cells. Let $A_j$ be the new entries in the last row and $B_i$ those in the last column, for $i,j\le n$.

Fix two rows with positive weight, say rows $1$ and $2$. Let $v=c_+-\sum_i\ell_iB_i$. If $v=0$, change $B_1$ by a tiny amount, so that $v\ne0$. For $x>0$ let $\red{e}=-vx$ and make these changes:

- The last row gets the weight $\red{e}$, and row $2$ gets $\ell_2-\red{e}$.
- In row $1$, replace $N_{1j}$ by $N_{1j}-\red{e}\,(A_j-N_{2j})/\ell_1$ for $j\le n$.
- The last column gets the sign $+1$, and the corner gets the entry $-\frac1x+B_2$.

The weights still have sum $0$. In an old column the sum changes by $-\red{e}(A_j-N_{2j})-\red{e}N_{2j}+\red{e}A_j=0$. In the last column it is
$$\sum_i\ell_iB_i-\red{e}B_2+\red{e}\Bigl(-\frac1x+B_2\Bigr)=\sum_i\ell_iB_i+v=c_+.$$
The weight $\red{e}$ is not $0$, so the new matrix is balanced if $x$ is small enough for the old weights to keep their signs. For small $x$ the entries outside the corner change so little that their order stays, and the corner is smaller than all of them. So the new matrix has the given order.

<!-- scene: I picked our table .. We may need to -->

### Part | Four and four

### Definition | Signed minors

For $x,y\in\mathbb R^4$ let $L(x,y)\in\mathbb R^4$ be the vector of signed $3\times3$ minors of the matrix with rows $(1,1,1,1)$, $x$ and $y$: entry $i$ is $(-1)^{i+1}$ times the determinant without column $i$. It is orthogonal to all three rows.

We use it for two pairs of columns $(a,b)$ and $(c,d)$ of a $4\times4$ matrix $W$, either disjoint or with exactly one common column. Let $x_i=W_{ia}-W_{ib}$ and $y_i=W_{ic}-W_{id}$.

### Lemma | Small tables

Let $W$ be an integer $4\times4$ matrix such that $(i,j)\prec(k,l)$ implies $W_{ij}\le W_{kl}$. The order $\prec$ is good if one of these holds for two pairs of columns as above:

- (i) $L(x,y)$ has two positive and two negative entries;
- (ii) $y=0$, and the entries of $x$ are two equal pairs with two different values.

The same is true with rows in place of columns.

#### Proof
Let $N_{ij}=2^{r}$, where $r$ is the rank of $(i,j)$ in the order. For every $\varepsilon>0$ the matrix $W+\varepsilon N$ has the order $\prec$. It is enough that for small $\varepsilon$ its vector $\ell=L(x,y)$ has two positive and two negative entries. Indeed, $\ell$ has sum $0$ and gives equal sums in columns $a$ and $b$, and in $c$ and $d$. If the pairs are disjoint, take $w=1$ on $a,b$ and $w=-1$ on $c,d$. If they share a column, take $w=1$ on the three columns and $w=-1$ on the fourth.

In case (i) the signs stay for small $\varepsilon$. In case (ii) let $y'_i=N_{ic}-N_{id}$, so $\ell=\varepsilon L(x',y')$ with $x'\to x$. If for example $x_1=x_2$, $x_3=x_4$ and $g=x_3-x_1$, then
$$L(x,y')=\bigl(g(y_4'-y_3'),\,-g(y_4'-y_3'),\,g(y_1'-y_2'),\,-g(y_1'-y_2')\bigr).$$
The numbers $y_i'$ are different, because different pairs of different powers of $2$ have different sums. So there are two entries of each sign, also for small $\varepsilon$.

<!-- scene: With four points per -->

### Lemma | Four and four

Every order of size $4$ is good.

#### Proof
Write $ij$ for the pair $(i,j)$. Two pairs are *in line* if they share the row or the column. We look at the largest and the smallest pairs, choose a matrix $W$ and apply Lemma 4. Entries of $W$ that are not named are $0$, and $L$ is given up to a positive factor. Renaming, transposing and reversing the order are allowed.

*The two largest are in line, or the third largest is in line with one of them.* Let $W=1$ on these two or three pairs. Up to symmetry there are three cases, all of kind (ii) with $y=0$:
$$\begin{array}{c|c|c}
W=1\text{ on}&\text{lines compared}&x\\\hline
11,12&\text{rows }(1,2),(3,4)&1,1,0,0\\
11,12,21&\text{columns }(1,3),(4,3)&1,1,0,0\\
11,12,23&\text{rows }(1,3),(4,3)&1,1,0,0
\end{array}$$

*The same for the smallest.* Reverse the order.

*Otherwise* no two of the three largest are in line, and no two of the three smallest. Rename so that the three largest are $11,22,33$, and let $W=1$ there. Up to symmetry there are eight sets of three smallest pairs. For seven of them let $W=-1$ on the set:
$$\begin{array}{c|c|c}
W=-1\text{ on}&\text{lines compared}&L\\\hline
12,21,34&\text{rows }(1,2),(3,4)&-1,-1,1,1\\
12,21,44&\text{columns }(1,3),(2,4)&1,3,-2,-2\\
12,23,34&\text{columns }(1,2),(1,4)&-1,-2,1,2\\
12,23,44&\text{columns }(1,3),(2,4)&-1,3,2,-4\\
12,24,41&\text{columns }(1,2),(3,4)&-1,-3,3,1\\
12,24,43&\text{columns }(1,2),(3,4)&-2,-4,5,1\\
12,34,43&\text{columns }(1,2),(3,4)&-1,-2,1,2
\end{array}$$
The eighth set is $12,23,31$. Here we also use the fourth smallest pair, which has three places up to symmetry. Let $W=-1$ on the four smallest pairs and $W=g$ on $11,22,33$:
$$\begin{array}{c|c|c|c}
\text{fourth}&g&\text{lines compared}&L\\\hline
13&0&\text{columns }(1,2),(3,4)&-1,1,-1,1\\
14&1&\text{rows }(1,4),(2,3)&-1,5,2,-6\\
44&0&\text{columns }(1,2),(3,4)&-1,1,-1,1
\end{array}$$
These thirteen cases cover all orders of size $4$.

<!-- scene: Groups of two or -->

### Part | The two smallest sizes

### Lemma | Two and two

Every order of size $2$ is realizable on a line.

#### Proof
Rename so that $11$ is the smallest pair, and transpose if necessary so that $12\prec21$. Then $22$ has three places.
$$\begin{array}{c|c|c}
\text{order}&\blue{p_1},\blue{p_2}&\gold{q_1},\gold{q_2}\\\hline
11\prec22\prec12\prec21&0,3&0,2\\
11\prec12\prec22\prec21&0,3&0,1\\
11\prec12\prec21\prec22&1,3&1,0
\end{array}$$
In each case the four distances are $0,1,2,3$ in the order that is asked for. Two points coincide here, and Lemma 10 moves them apart.

### Lemma | Opposite corners

Let $n=3$. Suppose that in some two rows and two columns, the largest and the smallest of the four pairs lie opposite each other. Then the order is realizable in the plane.

#### Proof
Rename so that $11$ is the largest and $22$ the smallest of $11,12,21,22$. Take a matrix $M$ with the order. Since $M_{12}+M_{21}-M_{22}$ is larger than $M_{12}$ and $M_{21}$, we can stretch the numbers above $\max(M_{12},M_{21})$ so that $M_{11}$ becomes $M_{12}+M_{21}-M_{22}$. The order stays, and now $M_{11}+M_{22}=M_{12}+M_{21}$.

Let $u=(1,1,-1)$, $P_i=(u_i,0)$ and $Q_j=(0,u_j)$. Then $|P_i-Q_j|^2=2$. With
$$\begin{aligned}A&=(M_{11},M_{21},0),&B&=(M_{13},M_{23},M_{33}),\\C&=(0,M_{12}-M_{11},0),&D&=(M_{31},M_{32},0)\end{aligned}$$
put $P_i'=\tfrac12\bigl(u_i(A_i+B_i),\,B_i-A_i\bigr)$ and $Q_j'=\tfrac12\bigl(D_j-C_j,\,u_j(C_j+D_j)\bigr)$. The product $\langle P_i-Q_j,P_i'-Q_j'\rangle$ is $A_i$ or $B_i$, for $u_j=1$ or $-1$, plus $C_j$ or $D_j$, for $u_i=1$ or $-1$. In all nine cells this is $M_{ij}$. Lemma 1 finishes the proof.

### Lemma | Triangle

Let $n=3$ and let $W$ be a matrix such that $(i,j)\prec(k,l)$ implies $W_{ij}\le W_{kl}$. Let $v(W)$ be the cross product of column $2$ minus column $1$ and column $3$ minus column $1$. If each $|v_i|$ is less than the sum of the other two, then the order is realizable in the plane.

#### Proof
This is the case $n=3$ of the criterion in the [earlier proof](https://projectdiderot.com/papers/f5c51bac-07d1-4e1f-b9c0-6a3b1c949899) posted on Diderot.

Let $M$ have the order. For small $\varepsilon>0$ the matrix $N=W+\varepsilon M$ has it too, and $(a,b,c)=v(N)$ still has the property. So $|a|,|b|,|c|$ are the sides of a triangle, and there are unit vectors in the plane with
$$aP_1+bP_2+cP_3=0,$$
where $P_1$ and $P_2$ are not parallel. Since $v(N)$ is orthogonal to the differences of the columns, $g=aN_{1j}+bN_{2j}+cN_{3j}$ does not depend on $j$.

Let $Q_j=0$, $P_1'=P_2'=0$, $P_3'=\frac gcP_3$, and let $Q_j'$ be the vector with $-\langle P_1,Q_j'\rangle=N_{1j}$ and $-\langle P_2,Q_j'\rangle=N_{2j}$. Then $|P_i-Q_j|=1$. Rows $1$ and $2$ of Lemma 1 hold by choice. In row $3$,
$$\frac gc-\langle P_3,Q_j'\rangle=\frac{g+\langle aP_1+bP_2,Q_j'\rangle}c=\frac{g-aN_{1j}-bN_{2j}}c=N_{3j}.$$
Lemma 1 finishes the proof.

### Lemma | Three and three

Every order of size $3$ is realizable in the plane.

#### Proof
If some two rows and two columns are as in Lemma 7, we are done. Otherwise, after renaming and perhaps transposing, Lemma 8 applies with one of these four matrices:
$$\begin{array}{c|cccc}
W&\begin{pmatrix}0&0&1\\0&1&0\\0&1&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&1&1\\1&0&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&3&1\\1&3&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&3&1\\3&1&1\end{pmatrix}\\\\
|v(W)|&1,1,1&1,1,1&2,2,3&4,2,3
\end{array}$$
This is a finite check. Of the $9!$ orders, $2304$ are not covered by Lemma 7. Up to renaming and transposing these are only $32$ orders, and each of them fits one of the four matrices. The Lean proof uses the same two lemmas but goes through the cases in a longer search.

<!-- scene: One final small nudge -->

### Part | Finishing the proof

### Lemma | General position

If an order is realizable in $\mathbb R^{n-1}$, it is realizable there by $2n$ points such that no $n$ of them lie on one hyperplane and all distances between any two of them are different.

#### Proof
Let $x_1,\dots,x_{2n}$ be the points $\blue{p_i},\gold{q_j}$ in any sequence. Let $y_s=(v,v^2,\dots,v^{n-1})$ with $v=2^s$, and move each point toward $y_s$: $x_s(t)=x_s+t\,(y_s-x_s)$. Both conditions say that finitely many polynomials in $t$ are not $0$. We check this at $t=1$, where $x_s(1)=y_s$.

- *Hyperplanes.* For $n$ points take the determinant with rows $(1,x_s(t))$. At $t=1$ it is a Vandermonde determinant of different numbers, so it is not $0$.
- *Distances.* For two pairs of points take the difference of the squared distances. At $t=1$ all distances are different. Indeed, $|y_s-y_r|$ for $r<s$ grows when $r$ gets smaller, and it is always less than $|y_s|$. And for $s'>s$ every coordinate of $y_{s'}-y_r$ with $r<s'$ is at least as large as that of $y_s$.

So all but finitely many $t$ satisfy both conditions. For small $t>0$ the order of the distances $|\blue{p_i}-\gold{q_j}|$ is unchanged.

<!-- scene: And thanks to the -->

### Lemma | No fewer dimensions

Count rows and columns in a circle, so $n+1$ means $1$. Take an order with $(i,j)\prec(i+1,j)$ whenever $i+1\ne j$. It is not realizable in $\mathbb R^m$ if $m\le n-2$.

#### Proof
Such an order exists: in column $j$ go once around from $(j,j)$ to $(j-1,j)$, and take the columns one after the other. This order and the statement are due to Almendra-Hernández and Martínez-Sandoval. Their proof uses Helly's theorem. The proof below is different.

Suppose points in $\mathbb R^m$ realize it. Let $D_{ij}=|\blue{p_i}-\gold{q_j}|^2$ and $A_{ij}=D_{i+1,j}-D_{ij}$. Then $A_{ij}>0$ if $i+1\ne j$, and $\sum_iA_{ij}=0$ for every $j$.

As $n>m+1$, there are numbers $\mu_j$, not all $0$, with $\sum_j\mu_j=0$ and $\sum_j\mu_j\gold{q_j}=0$. Then $\sum_j\mu_jD_{ij}=\sum_j\mu_j|\gold{q_j}|^2$ is the same for all $i$, so $\sum_j\mu_jA_{ij}=0$ for every $i$. Let $s_j=1$ if $\mu_j>0$ and $s_j=-1$ otherwise. By the two zero sums,
$$T=\sum_{i,j}\mu_j\,(s_{i+1}-s_j)\,A_{ij}=0.$$
But no term is positive. For $i+1=j$ it is $0$. Otherwise $A_{ij}>0$, and $\mu_j(s_{i+1}-s_j)\le0$ by the choice of $s_j$. And one term is negative: take $j$ with $\mu_j>0$ and $i$ with $\mu_{i+1}<0$. So $T<0$, a contradiction.

<!-- scene: So for two equal -->

### Conclusion

For $n=2$ and $n=3$ use Lemmas 6 and 9. By Lemma 5 all orders of size $4$ are good, by induction with Lemma 3 all orders of every size $n\ge4$ are good, and by Lemma 2 they are realizable in $\mathbb R^{\gold{n-1}}$. Lemma 10 adds the two extra properties, and Lemma 11 shows that no smaller dimension is enough for all orders.
