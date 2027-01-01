/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FunctionFieldKernel.Trees.Lat
public import FunctionFieldKernel.Trees.Prod

/-!
# The orders `O_ξ` attached to points of `Tr`

`Sys k D F` records splittings `ρ i : D → M₂(F i)` of a `k`-algebra `D` and the
`S`-order `OS`. Then `ord ξ = {x ∈ OS | ρ i x preserves ξ i for all i}`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

set_option linter.unusedSectionVars false

/-- Splittings of the algebra `D` at the places `i`, and the `S`-order. -/
structure Sys (k D : Type) {ι : Type} (F : ι → Type) [Field k] [Ring D] [_root_.Algebra k D]
    [∀ i, Field (F i)] [∀ i, DVal (F i)] [∀ i, _root_.Algebra k (F i)] where
  /-- The splitting at `i`. -/
  ρ : ∀ i, D →ₐ[k] M2 (F i)
  /-- The reduced norm. -/
  nrd : D → k
  /-- The reduced trace. -/
  trd : D → k
  det_ρ : ∀ i x, (ρ i x).det = algebraMap k (F i) (nrd x)
  tr_ρ : ∀ i x, tr (ρ i x) = algebraMap k (F i) (trd x)
  /-- The `S`-order `O_S`. -/
  OS : Subring D

variable {k D ι : Type} {F : ι → Type} [Field k] [Ring D] [_root_.Algebra k D]
  [∀ i, Field (F i)] [∀ i, DVal (F i)] [∀ i, _root_.Algebra k (F i)]

variable (F) in
/-- The valuation `ord_i` of an element of `k`. -/
def ordF (i : ι) (c : k) : ℤ := -ex (algebraMap k (F i) c)

theorem ex_alg (i : ι) (c : k) : ex (algebraMap k (F i) c) = -ordF F i c := (neg_neg _).symm

theorem alg_ne (i : ι) {c : k} (hc : c ≠ 0) : algebraMap k (F i) c ≠ 0 :=
  (map_ne_zero _).2 hc

namespace Sys

variable (S : Sys k D F)

/-! ### The action -/

/-- The image of a unit of `D` in `∏ᵢ GL₂(F i)`. -/
def act : Dˣ →* ∀ i, G2 (F i) := MonoidHom.pi fun i => Units.map (S.ρ i).toMonoidHom

@[simp] theorem mat_act (g : Dˣ) (i : ι) : mat (S.act g i) = S.ρ i g := rfl

theorem mat_act_inv (g : Dˣ) (i : ι) : mat (S.act g i)⁻¹ = S.ρ i ((g⁻¹ : Dˣ) : D) := rfl

theorem dex_act (g : Dˣ) (i : ι) : dex (S.act g i) = -ordF F i (S.nrd g) := by
  rw [dex, mat_act, S.det_ρ, ex_alg]

theorem dex_act_of_one {g : Dˣ} (hg : S.nrd g = 1) (i : ι) : dex (S.act g i) = 0 :=
  dex_of_det_one (by rw [mat_act, S.det_ρ, hg, map_one])

/-- The action of `Dˣ` on `Tr`. -/
def mv (g : Dˣ) (x : Tr F) : Tr F := fun i => S.act g i • x i

theorem mv_apply (g : Dˣ) (x : Tr F) (i : ι) : S.mv g x i = S.act g i • x i := rfl

@[simp] theorem mv_one (x : Tr F) : S.mv 1 x = x := by
  funext i; rw [mv_apply, map_one, Pi.one_apply, one_smul]

theorem mv_mul (g h : Dˣ) (x : Tr F) : S.mv (g * h) x = S.mv g (S.mv h x) := by
  funext i; rw [mv_apply, map_mul, Pi.mul_apply, mul_smul]; rfl

@[simp] theorem mv_inv_mv (g : Dˣ) (x : Tr F) : S.mv g⁻¹ (S.mv g x) = x := by
  rw [← mv_mul, inv_mul_cancel, mv_one]

@[simp] theorem mv_mv_inv (g : Dˣ) (x : Tr F) : S.mv g (S.mv g⁻¹ x) = x := by
  rw [← mv_mul, mul_inv_cancel, mv_one]

/-- The action on `Tr` of any group mapping to `Dˣ`. -/
@[reducible] def mulAction {Γ : Type} [Group Γ] (f : Γ →* Dˣ) : MulAction Γ (Tr F) where
  smul g x := S.mv (f g) x
  one_smul x := by change S.mv (f 1) x = x; rw [map_one, mv_one]
  mul_smul g h x := by change S.mv (f (g * h)) x = _; rw [map_mul, mv_mul]; rfl

/-- The image of a unit of norm one in `G_f`. -/
def toGf {Γ : Type} [Group Γ] (f : Γ →* Dˣ) (hf : ∀ g, S.nrd (f g) = 1) : Γ →* Gf F where
  toFun g i := ⟨S.ρ i (f g), by rw [S.det_ρ, hf, map_one]⟩
  map_one' := by funext i; ext1; change S.ρ i (f 1) = 1; simp
  map_mul' g h := by funext i; ext1; change S.ρ i (f (g * h)) = S.ρ i (f g) * S.ρ i (f h); simp

theorem toGf_smul {Γ : Type} [Group Γ] (f : Γ →* Dˣ) (hf : ∀ g, S.nrd (f g) = 1) (g : Γ)
    (x : Tr F) : S.toGf f hf g • x = S.mv (f g) x := by
  funext i
  rw [gf_smul_apply, mv_apply, show toG (S.toGf f hf g i) = S.act (f g) i from Units.ext rfl]

@[simp] theorem dst_mv (g : Dˣ) (x y : Tr F) (i : ι) :
    dst (S.mv g x i) (S.mv g y i) = dst (x i) (y i) := dst_smul _ _ _

theorem even_dst_mv_iff (g : Dˣ) (x : Tr F) (i : ι) :
    Even (dst (x i) (S.mv g x i)) ↔ Even (ordF F i (S.nrd g)) := by
  rw [mv_apply, ← dist_eq_dst, even_dist_smul_iff, dex_act, even_neg]

theorem same_mv {g : Dˣ} (hg : S.nrd g = 1) (x : Tr F) : Same x (S.mv g x) := fun i =>
  even_dst_smul (S.dex_act_of_one hg i) _

/-! ### The orders -/

/-- The order `O_ξ`. -/
def ord (x : Tr F) : Subring D where
  carrier := {y | y ∈ S.OS ∧ ∀ i, Pres (x i) (S.ρ i y)}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun i => by rw [map_mul]; exact Near.mul (ha.2 i) (hb.2 i)⟩
  one_mem' := ⟨one_mem _, fun i => by rw [map_one]; exact near_one _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun i => by rw [map_add]; exact Near.add (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨zero_mem _, fun i => by rw [map_zero]; exact near_zero _ _⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun i => by rw [map_neg]; exact Near.neg (ha.2 i)⟩

variable {S}

theorem mem_ord {x : Tr F} {y : D} : y ∈ S.ord x ↔ y ∈ S.OS ∧ ∀ i, Pres (x i) (S.ρ i y) :=
  Iff.rfl

theorem ord_le (x : Tr F) : S.ord x ≤ S.OS := fun _ h => h.1

theorem mem_ord_o {y : D} : y ∈ S.ord (o F) ↔ y ∈ S.OS ∧ ∀ i, MBd 0 (S.ρ i y) :=
  and_congr_right fun _ => forall_congr' fun _ => near_root

theorem ord_of_isEmpty [IsEmpty ι] (x : Tr F) : S.ord x = S.OS :=
  le_antisymm (ord_le x) fun _ h => ⟨h, isEmptyElim⟩

theorem ρ_smul (i : ι) (c : k) (y : D) : S.ρ i (c • y) = algebraMap k (F i) c • S.ρ i y := by
  rw [map_smul, algebraMap_smul]

/-- `O_{gξ} = g O_ξ g⁻¹`. -/
theorem mem_ord_mv {g : Dˣ} (h1 : (g : D) ∈ S.OS) (h2 : ((g⁻¹ : Dˣ) : D) ∈ S.OS)
    {x : Tr F} {y : D} : y ∈ S.ord (S.mv g x) ↔ ((g⁻¹ : Dˣ) : D) * y * g ∈ S.ord x := by
  rw [mem_ord, mem_ord]
  refine and_congr ⟨fun h => mul_mem (mul_mem h2 h) h1, fun h => ?_⟩
    (forall_congr' fun i => ?_)
  · have := mul_mem (mul_mem h1 h) h2
    rwa [mul_assoc, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at this
  · rw [mv_apply, Pres, near_smul, mat_act_inv, mat_act, map_mul, map_mul]

theorem conj_mem_ord_mv {g : Dˣ} (h1 : (g : D) ∈ S.OS) (h2 : ((g⁻¹ : Dˣ) : D) ∈ S.OS)
    {x : Tr F} {y : D} : (g : D) * y * ((g⁻¹ : Dˣ) : D) ∈ S.ord (S.mv g x) ↔ y ∈ S.ord x := by
  rw [mem_ord_mv h1 h2]; simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]

/-- Conjugation-closure: if `conj y = trd y - y` and `trd y ∈ OS`, then `conj y ∈ O_ξ`. -/
theorem conj_mem_ord {x : Tr F} {y : D} (hy : y ∈ S.ord x)
    (ht : algebraMap k D (S.trd y) ∈ S.OS) : algebraMap k D (S.trd y) - y ∈ S.ord x := by
  refine ⟨sub_mem ht hy.1, fun i => ?_⟩
  have := Near.adj (hy.2 i)
  rw [adj_eq, S.tr_ρ, ← _root_.Algebra.algebraMap_eq_smul_one] at this
  rwa [map_sub, AlgHom.commutes]

/-! ### Displacement -/

/-- A unit of norm one in `O_S` fixes `ξ` exactly when it lies in `O_ξ`. -/
theorem mv_eq_iff {g : Dˣ} (hg : S.nrd g = 1) (hS : (g : D) ∈ S.OS) (x : Tr F) :
    S.mv g x = x ↔ (g : D) ∈ S.ord x := by
  rw [mem_ord, and_iff_right hS, funext_iff]
  exact forall_congr' fun i => smul_eq_iff_pres (S.dex_act_of_one hg i) _

/-- `d(ξ_i, g ξ_i) ≤ 2a` exactly when `c g` preserves `ξ_i`, for any `c` with `ord_i c = a`. -/
theorem dst_mv_le_iff {g : Dˣ} (hg : S.nrd g = 1) (x : Tr F) (i : ι) {c : k} (hc : c ≠ 0)
    {a : ℕ} (ha : ordF F i c = a) :
    dst (x i) (S.mv g x i) ≤ 2 * a ↔ Pres (x i) (S.ρ i (c • (g : D))) := by
  rw [ρ_smul]
  exact dst_le_iff_pres (S.dex_act_of_one hg i) _ (alg_ne i hc) (by rw [ex_alg, ha])

/-- Upper bound on the displacement from a denominator. -/
theorem dst_mv_le_of_mem {g : Dˣ} (hg : S.nrd g = 1) {x : Tr F} {c : k} (hc : c ≠ 0)
    (h : c • (g : D) ∈ S.ord x) (i : ι) {a : ℕ} (ha : ordF F i c ≤ a) :
    dst (x i) (S.mv g x i) ≤ 2 * a := by
  rw [mv_apply, dst_le_iff_near (S.dex_act_of_one hg i)]
  have h1 := h.2 i
  rw [ρ_smul, Pres, ← add_neg_cancel (ex (algebraMap k (F i) c)),
    near_smul_left (alg_ne i hc), ex_alg, neg_neg] at h1
  exact h1.mono ha

/-- Simultaneous form: `c g ∈ O_ξ` exactly when every displacement is at most `2 ord_i c`. -/
theorem smul_mem_ord_iff {g : Dˣ} (hg : S.nrd g = 1) {x : Tr F} {c : k} (hc : c ≠ 0)
    (hS : c • (g : D) ∈ S.OS) {a : ι → ℕ} (ha : ∀ i, ordF F i c = a i) :
    c • (g : D) ∈ S.ord x ↔ ∀ i, dst (x i) (S.mv g x i) ≤ 2 * a i := by
  rw [mem_ord, and_iff_right hS]
  exact forall_congr' fun i => (dst_mv_le_iff hg x i hc (ha i)).symm

theorem le_dst_mv_of_trd {g : Dˣ} (hg : S.nrd g = 1) (x : Tr F) (i : ι) {a : ℕ}
    (ht : S.trd g ≠ 0) (ha : ordF F i (S.trd g) ≤ -a) : 2 * a ≤ dst (x i) (S.mv g x i) :=
  le_dst_of_tr (S.dex_act_of_one hg i) _ (by rw [mat_act, S.tr_ρ]; exact alg_ne i ht)
    (by rw [mat_act, S.tr_ρ, ex_alg]; omega)

theorem le_dst_mv_of_disc {g : Dˣ} (hg : S.nrd g = 1) (x : Tr F) (i : ι) {a : ℕ}
    (ht : S.trd g ^ 2 - 4 ≠ 0) (ha : ordF F i (S.trd g ^ 2 - 4) ≤ -(2 * a)) :
    2 * a ≤ dst (x i) (S.mv g x i) := by
  have e : disc (mat (S.act g i)) = algebraMap k (F i) (S.trd g ^ 2 - 4) := by
    rw [disc, mat_act, S.tr_ρ, S.det_ρ, hg]; simp [sq, map_ofNat]
  exact le_dst_of_disc (S.dex_act_of_one hg i) _ (by rw [e]; exact alg_ne i ht)
    (by rw [e, ex_alg]; omega)

/-- Exact displacement, the form used in Lemma 17: `c g ∈ O_ξ` with `ord_i c = a` and
`ord_i (trd g) = -a` give `d(ξ_i, g ξ_i) = 2a`. -/
theorem dst_mv_eq {g : Dˣ} (hg : S.nrd g = 1) {x : Tr F} {c : k} (hc : c ≠ 0)
    (h : c • (g : D) ∈ S.ord x) (i : ι) {a : ℕ} (ha : ordF F i c = a)
    (ht : S.trd g ≠ 0) (hta : ordF F i (S.trd g) = -a) : dst (x i) (S.mv g x i) = 2 * a :=
  le_antisymm (dst_mv_le_of_mem hg hc h i ha.le) (le_dst_mv_of_trd hg x i ht hta.le)

/-- The kernel at `(ξ, g ξ)` in the situation of Lemma 17. -/
theorem Wt_mv [Fintype ι] {g : Dˣ} (hg : S.nrd g = 1) {x : Tr F} {j : ι → ℕ}
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ c • (g : D) ∈ S.ord x ∧ ordF F i c = j i ∧
      S.trd g ≠ 0 ∧ ordF F i (S.trd g) = -(j i)) (T : ℕ) :
    Wt T x (S.mv g x) = dens (qs F) T j :=
  Wt_eq_dens T fun i => let ⟨_, hc, hm, ha, ht, hta⟩ := h i; dst_mv_eq hg hc hm i ha ht hta

theorem Wt_mv_mv [Fintype ι] (T : ℕ) (g : Dˣ) (x y : Tr F) :
    Wt T (S.mv g x) (S.mv g y) = Wt T x y :=
  W_map (isRegularTrees F) T (fun i => (S.act g i • ·)) (fun _ a b => dist_smul _ a b) x y

/-- Displacement bound for an arbitrary unit with `c g ∈ O_ξ`. -/
theorem dst_mv_le_of_mem' {g : Dˣ} {x : Tr F} {c : k} (hc : c ≠ 0)
    (h : c • (g : D) ∈ S.ord x) (i : ι) :
    (dst (x i) (S.mv g x i) : ℤ) ≤ 2 * ordF F i c + ordF F i (S.nrd g) := by
  have h1 := h.2 i
  rw [ρ_smul, Pres, ← add_neg_cancel (ex (algebraMap k (F i) c)),
    near_smul_left (alg_ne i hc), ex_alg, neg_neg] at h1
  have := dst_le_of_near (g := S.act g i) h1
  rwa [dex_act, sub_neg_eq_add] at this

/-! ### Commensurability of the orders -/

/-- If `ord_i c ≥ d(ξ_i, ξ'_i)` for all `i` and `c ∈ O_S`, then `c O_ξ ⊆ O_ξ'`. -/
theorem smul_mem_ord_of_mem {x y : Tr F} {c : k} (hc : algebraMap k D c ∈ S.OS)
    (hd : ∀ i, c ≠ 0 → (dst (x i) (y i) : ℤ) ≤ ordF F i c) {z : D} (hz : z ∈ S.ord x) :
    c • z ∈ S.ord y := by
  by_cases h0 : c = 0
  · rw [h0, zero_smul]; exact zero_mem _
  refine ⟨by rw [_root_.Algebra.smul_def]; exact mul_mem hc hz.1, fun i => ?_⟩
  rw [ρ_smul]
  exact pres_of_pres (hz.2 i) ((bd_iff (alg_ne i h0)).2 (by rw [ex_alg]; have := hd i h0; omega))

/-! ### The right ideal attached to a point -/

variable (S) in
/-- The right `O_o`-ideal `L_ξ ⊆ O_S` whose left order is `O_ξ`. Its local norm has
valuation `0` or `1` at each place. -/
def lat (x : Tr F) : AddSubgroup D where
  carrier := {y | y ∈ S.OS ∧ ∀ i, InLat (x i) (S.ρ i y)}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  zero_mem' := ⟨zero_mem _, fun i => by rw [map_zero]; exact inLat_zero _⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun i => by rw [map_neg]; exact (ha.2 i).neg⟩

theorem mem_lat {x : Tr F} {y : D} : y ∈ S.lat x ↔ y ∈ S.OS ∧ ∀ i, InLat (x i) (S.ρ i y) :=
  Iff.rfl

theorem mem_lat_o {y : D} : y ∈ S.lat (o F) ↔ y ∈ S.ord (o F) := by
  rw [mem_lat, mem_ord_o]; exact and_congr_right fun _ => forall_congr' fun _ => inLat_root

/-- `L_{gξ} = g L_ξ`. -/
theorem mul_mem_lat_mv {g : Dˣ} (hg : S.nrd g = 1) (h1 : (g : D) ∈ S.OS)
    (h2 : ((g⁻¹ : Dˣ) : D) ∈ S.OS) {x : Tr F} {y : D} :
    (g : D) * y ∈ S.lat (S.mv g x) ↔ y ∈ S.lat x := by
  rw [mem_lat, mem_lat]
  refine and_congr ⟨fun h => ?_, fun h => mul_mem h1 h⟩ (forall_congr' fun i => ?_)
  · simpa using mul_mem h2 h
  · rw [map_mul]; exact inLat_smul (S.dex_act_of_one hg i) _ _

theorem mem_lat_mv {g : Dˣ} (hg : S.nrd g = 1) (h1 : (g : D) ∈ S.OS)
    (h2 : ((g⁻¹ : Dˣ) : D) ∈ S.OS) {x : Tr F} {y : D} :
    y ∈ S.lat (S.mv g x) ↔ ((g⁻¹ : Dˣ) : D) * y ∈ S.lat x := by
  rw [← mul_mem_lat_mv (x := x) hg h1 h2, Units.mul_inv_cancel_left]

theorem mul_mem_lat_right {x : Tr F} {y z : D} (hy : y ∈ S.lat x) (hz : z ∈ S.ord (o F)) :
    y * z ∈ S.lat x :=
  ⟨mul_mem hy.1 hz.1, fun i => by rw [map_mul]; exact (hy.2 i).mul_right ((mem_ord_o.1 hz).2 i)⟩

theorem mul_mem_lat_left {x : Tr F} {y z : D} (hz : z ∈ S.ord x) (hy : y ∈ S.lat x) :
    z * y ∈ S.lat x :=
  ⟨mul_mem hz.1 hy.1, fun i => by rw [map_mul]; exact (hy.2 i).mul_left (hz.2 i)⟩

/-- Elements of `L_ξ` have integral norm at every place. -/
theorem ordF_nrd_nonneg {x : Tr F} {y : D} (hy : y ∈ S.lat x) (i : ι) :
    0 ≤ ordF F i (S.nrd y) := by
  have := (hy.2 i).det
  rw [S.det_ρ] at this
  by_cases h0 : S.nrd y = 0
  · rw [h0, ordF, map_zero, ex, map_zero]; simp
  · rw [bd_iff (alg_ne i h0), ex_alg] at this; omega

/-- An element of `L_ξ` of small norm valuation moves `o` close to `ξ`. -/
theorem dst_le_of_mem_lat {x : Tr F} {g : Dˣ} (h : (g : D) ∈ S.lat x) (i : ι) :
    (dst (S.mv g (o F) i) (x i) : ℤ) ≤ ordF F i (S.nrd g) := by
  have := dst_le_of_inLat (g := S.act g i) (h.2 i)
  rw [dex_act, neg_neg, dst_comm] at this
  rwa [mv_apply, o, smul_root]

/-- With a fixed twist `r`: if `g r ∈ L_ξ` then `d(g o, ξ)` is bounded. -/
theorem dst_le_of_mul_mem_lat {x : Tr F} {g : Dˣ} (hg : S.nrd g = 1) (r : Dˣ)
    (h : (g : D) * r ∈ S.lat x) (i : ι) :
    (dst (S.mv g (o F) i) (x i) : ℤ) ≤ ordF F i (S.nrd r) + dst (root (F i)) (S.mv r (o F) i) := by
  have h1 := dst_le_of_mem_lat (g := g * r) h i
  have hn : ordF F i (S.nrd (g * r : Dˣ)) = ordF F i (S.nrd r) := by
    have := dex_act (S := S) (g * r) i
    rw [map_mul, Pi.mul_apply, dex_mul, dex_act_of_one S hg, zero_add, dex_act] at this; omega
  rw [hn, mv_mul] at h1
  have h2 := dst_triangle (S.mv g (o F) i) (S.mv g (S.mv r (o F)) i) (x i)
  rw [dst_mv] at h2
  change _ ≤ dst (root (F i)) _ + _ at h2
  omega

/-- `c L_ξ ⊆ O_o` when `ord_i c ≥ d(o_i, ξ_i)`. -/
theorem smul_mem_ord_o_of_mem_lat {x : Tr F} {c : k} (hc : algebraMap k D c ∈ S.OS)
    (hd : ∀ i, c ≠ 0 → (dst (root (F i)) (x i) : ℤ) ≤ ordF F i c) {z : D} (hz : z ∈ S.lat x) :
    c • z ∈ S.ord (o F) := by
  by_cases h0 : c = 0
  · rw [h0, zero_smul]; exact zero_mem _
  refine mem_ord_o.2 ⟨by rw [_root_.Algebra.smul_def]; exact mul_mem hc hz.1, fun i => ?_⟩
  rw [ρ_smul]
  have := hd i h0
  exact (mbd_smul_of_le (bd_ex _) (hz.2 i).mbd).mono (by rw [ex_alg]; omega)

/-- `c O_o ⊆ L_ξ` when `ord_i c > d(o_i, ξ_i)`. -/
theorem smul_mem_lat_of_mem_ord_o {x : Tr F} {c : k} (hc : algebraMap k D c ∈ S.OS)
    (hd : ∀ i, c ≠ 0 → (dst (root (F i)) (x i) : ℤ) + 1 ≤ ordF F i c) {z : D}
    (hz : z ∈ S.ord (o F)) : c • z ∈ S.lat x := by
  by_cases h0 : c = 0
  · rw [h0, zero_smul]; exact zero_mem _
  rw [mem_ord_o] at hz
  refine ⟨by rw [_root_.Algebra.smul_def]; exact mul_mem hc hz.1, fun i => ?_⟩
  rw [ρ_smul]
  have := hd i h0
  exact inLat_of_mbd ((mbd_smul_of_le (bd_ex _) (hz.2 i)).mono (by rw [ex_alg]; omega))

end Sys

end

end KernelCore.Trees
