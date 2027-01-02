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

public import ThinPart.LevelTheory.LocalLevel
public import ThinPart.LevelTheory.LapTrace
public import ThinPart.LevelTheory.GlobalLat
public import ThinPart.LieArith.Primes

@[expose] public section

set_option linter.all false

/-!
# The global level bound for a group preserving a lattice

Let `G` act on a full `𝓞 K`-lattice `L ⊆ K ^ n` by matrices of determinant one, and let `H`
contain all elements congruent to `1` modulo some `M > 0`. For a family `t` in `H` with
`lapDet ρ t ≠ 0`, the number of cosets of `H` fixed by `t` is at most
`exp (C (d + log |N (lapDet ρ t)| + E)) [G : H] ^ (1 - α/2)`, provided that outside a set of
primes of total logarithmic norm `E` the top layer at each prime has saving `α`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset Real IsDedekindDomain NumberField Place

noncomputable section

/-- Primes of a number field. -/
abbrev Prime' (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- `log N v`. -/
def logq (v : Prime' K) : ℝ := log (Ideal.absNorm v.asIdeal)

theorem logq_nonneg (v : Prime' K) : 0 ≤ logq v := log_natCast_nonneg _

/-- `log |N a|`. -/
def logN (a : 𝓞 K) : ℝ := log (Algebra.norm ℤ a).natAbs

/-- The valuation of `a` at `v`. -/
def ordv (v : Prime' K) (a : 𝓞 K) : ℕ := multiplicity v.asIdeal (Ideal.span {a})

theorem ds_inv_ordv (v : Prime' K) {a : 𝓞 K} (ha : a ≠ 0) :
    (ofPrime v).Ds (-(ordv v a : ℤ)) (a : K)⁻¹ := by
  have := (ofVal_ofPrime v).ds_inv (a := a) (by simpa using ha)
  rwa [ord_coe v ha] at this

theorem sum_ordv_le {a : 𝓞 K} (ha : a ≠ 0) (s : Finset (Prime' K)) :
    ∑ v ∈ s, (ordv v a : ℝ) * logq v ≤ logN a := by
  simpa [ord_coe _ ha, ordv, logq, logN] using sum_ord_le ha s

/-! ### Norms -/

theorem norm_prod_emb (a : 𝓞 K) :
    ∏ σ : K →+* ℂ, ‖σ (a : K)‖ = ((Algebra.norm ℤ a).natAbs : ℝ) := by
  rw [← norm_prod, Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K) |> fun h =>
    (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => σ (a : K))
      (fun σ : K →ₐ[ℚ] ℂ => σ (a : K)) fun _ => rfl).trans h.symm, ← Algebra.coe_norm_int]
  simp

theorem one_le_norm_prod_emb {a : 𝓞 K} (ha : a ≠ 0) : 1 ≤ ∏ σ : K →+* ℂ, ‖σ (a : K)‖ := by
  rw [norm_prod_emb]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simpa using ha)

/-! ### Local and global membership in a lattice -/

theorem exists_den_of_mem_loc (v : Prime' K) {L : Submodule (𝓞 K) (Fin n → K)} {x : Fin n → K}
    (hx : x ∈ loc v L) : ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ d • x ∈ L := by
  refine loc_induction v (p := fun x => ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ d • x ∈ L) hx
    (fun x hx => ⟨1, (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top, by simpa using hx⟩)
    ⟨1, (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top, by simp⟩ ?_ ?_
  · rintro x y ⟨d, hd, hx⟩ ⟨d', hd', hy⟩
    refine ⟨d * d', fun h => (v.isPrime.mem_or_mem h).elim hd hd', ?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)
  · rintro a ha x ⟨d, hd, hx⟩
    obtain ⟨m, d', e⟩ := v.exists_primeCompl_mul_eq_of_integer a ((ofVal_ofPrime v).mem_iff.1 ha)
    refine ⟨d' * d, fun h => (v.isPrime.mem_or_mem h).elim d'.2 hd, ?_⟩
    have : ((d' : 𝓞 K) * d) • a • x = (m * d) • x := by
      rw [← algebraMap_smul K ((d' : 𝓞 K) * d), ← algebraMap_smul K (m * d), smul_smul, map_mul,
        map_mul, ← e]; congr 1; ring
    rw [this, mul_smul]; exact L.smul_mem _ hx

theorem mem_of_forall_mem_loc {L : Submodule (𝓞 K) (Fin n → K)} {x : Fin n → K}
    (h : ∀ v, x ∈ loc v L) : x ∈ L := by
  let I : Ideal (𝓞 K) := L.comap (LinearMap.toSpanSingleton (𝓞 K) _ x)
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨d, hd, hx⟩ := exists_den_of_mem_loc ⟨m, hm.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩ (h _)
    exact hd (hle hx)
  have : (1 : 𝓞 K) ∈ I := hI ▸ Submodule.mem_top
  simpa [I] using this

/-- `A` maps `L` into `M L`. -/
def MapsInto (L : Submodule (𝓞 K) (Fin n → K)) (M : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x ∈ L, ∃ y ∈ L, A *ᵥ x = (M : K) • y

/-! ### Groups preserving a lattice -/

/-- A representation of `G` by matrices of determinant one preserving a full lattice, with a
local basis at every prime. -/
structure LatRep (K : Type) [Field K] [NumberField K] (n : ℕ) (G : Type*) [Group G] where
  ρ : G →* Matrix (Fin n) (Fin n) K
  L : Submodule (𝓞 K) (Fin n → K)
  stab : ∀ g, ∀ x ∈ L, ρ g *ᵥ x ∈ L
  det : ∀ g, (ρ g).det = 1
  B : Prime' K → (Matrix (Fin n) (Fin n) K)ˣ
  mem : ∀ v x, x ∈ loc v L ↔ x ∈ (ofPrime v).colLat (B v) 0

/-- Parameters of the saving on the top layers: at most `J ^ (1 - α)` fixed cosets, or
`exp κ · J ^ (1 - α)` when `log J ≥ β log q`. -/
structure TopPar where
  α : ℝ
  κ : ℝ
  β : ℝ
  α_pos : 0 < α
  α_le : α ≤ 1
  κ_nonneg : 0 ≤ κ
  β_pos : 0 < β

namespace LatRep

variable {G : Type*} [Group G]

/-- Choice of local bases. -/
def mk' (ρ : G →* Matrix (Fin n) (Fin n) K) (L : Submodule (𝓞 K) (Fin n → K)) (hfg : L.FG)
    (hsp : Submodule.span K (L : Set (Fin n → K)) = ⊤) (stab : ∀ g, ∀ x ∈ L, ρ g *ᵥ x ∈ L)
    (det : ∀ g, (ρ g).det = 1) : LatRep K n G :=
  ⟨ρ, L, stab, det, fun v => (exists_basis_loc v hfg hsp).choose,
    fun v => (exists_basis_loc v hfg hsp).choose_spec⟩

variable (Y : LatRep K n G)

/-- The representation in the local basis at `v`. -/
def ρv (v : Prime' K) : G →* Matrix (Fin n) (Fin n) K := rebaseRep Y.ρ (Y.B v)

theorem dm_ρv_iff (v : Prime' K) {j : ℤ} {A : Matrix (Fin n) (Fin n) K} :
    (ofPrime v).Dm j ((((Y.B v)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
      A * (Y.B v : Matrix (Fin n) (Fin n) K)) ↔
      ∀ x ∈ loc v Y.L, A *ᵥ x ∈ (ofPrime v).colLat (Y.B v) j := by
  have := dm_conj_iff (P := ofPrime v) (M := A) (i := 0) (j := j)
    (Ad.isUnit_det_units (Y.B v))
  rw [sub_zero, ← Matrix.coe_units_inv] at this
  simp only [this, Y.mem]

theorem int (v : Prime' K) (g : G) : (ofPrime v).Dm 0 (Y.ρv v g) :=
  (Y.dm_ρv_iff v).2 fun _ hx => (Y.mem v _).1 (mulVec_mem_loc v (Y.stab g) hx)

theorem detv (v : Prime' K) (g : G) : (Y.ρv v g).det = 1 := by rw [ρv, det_rebaseRep, Y.det]

/-- The congruence subgroup of level `j` at `v`. -/
def congAt (v : Prime' K) (j : ℕ) : Subgroup G := cg (ofPrime v) (Y.ρv v) (Y.int v) j

instance (v : Prime' K) (j : ℕ) : (Y.congAt v j).Normal :=
  inferInstanceAs (cg (ofPrime v) (Y.ρv v) (Y.int v) j).Normal

theorem ρv_sub_one (v : Prime' K) (g : G) : Y.ρv v g - 1 =
    ((Y.B v)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * (Y.ρ g - 1) * (Y.B v : _) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, Units.inv_mul]; rfl

/-- `congAt` does not depend on the local basis. -/
theorem mem_congAt {v : Prime' K} {j : ℕ} {g : G} : g ∈ Y.congAt v j ↔
    ∀ x ∈ loc v Y.L, ((ofPrime v).π ^ j)⁻¹ • ((Y.ρ g - 1) *ᵥ x) ∈ loc v Y.L := by
  rw [congAt, mem_cg, ρv_sub_one, dm_ρv_iff]
  refine forall₂_congr fun x _ => ?_
  have hB := Ad.isUnit_det_units (Y.B v)
  rw [Y.mem, mem_colLat_iff hB, mem_colLat_iff hB, mulVec_smul, ← zpow_natCast, ← _root_.zpow_neg]
  have := Dv.zpow_smul (P := ofPrime v) (i := j) (x := ((Y.B v : Matrix (Fin n) (Fin n) K))⁻¹ *ᵥ
    (Y.ρ g - 1) *ᵥ x) (-(j : ℤ))
  rw [add_neg_cancel] at this
  exact this.symm

variable {ι : Type*} [Fintype ι]

theorem lapDet_ρv (v : Prime' K) (t : ι → G) : lapDet (Y.ρv v) t = lapDet Y.ρ t :=
  lapDet_rebaseRep _ _ _

theorem exists_int_lapDet (t : ι → G) : ∃ a : 𝓞 K, (a : K) = lapDet Y.ρ t :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => by
    rw [← Y.lapDet_ρv v, ← (ofVal_ofPrime v).mem_iff]
    exact (dop_lapMat (U := ⊤) (fun g _ => Y.int v g) fun _ => trivial).det_mem

/-- Elements deep at all primes dividing `M` are congruent to `1` modulo `M`. -/
theorem mapsInto_of_mem {M : ℕ} (hM : 0 < M) {g : G}
    (h : ∀ v, g ∈ Y.congAt v (ordv v (M : 𝓞 K))) : MapsInto Y.L M (Y.ρ g - 1) := by
  intro x hx
  have hM' : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨(M : K)⁻¹ • ((Y.ρ g - 1) *ᵥ x), mem_of_forall_mem_loc fun v => ?_,
    by rw [smul_smul, mul_inv_cancel₀ hM0, one_smul]⟩
  have h1 := (Y.dm_ρv_iff v).1 (Y.ρv_sub_one v g ▸ mem_cg.1 (h v)) x (mem_loc v hx)
  obtain ⟨y, hy, e⟩ := mem_colLat.1 h1
  have h2 := ds_inv_ordv v hM'
  rw [← e, ← mulVec_smul, Y.mem]
  refine mem_colLat.2 ⟨_, ?_, rfl⟩
  have := Dv.smul h2 hy
  simpa using this

/-! ### The bound -/

/-- The hypothesis on the top layers: at every prime `v` outside `bad` at which `lapDet` is a
unit, for `W` cut out by congruence conditions at other primes and `H` between the first
congruence subgroup of `W` at `v` and `W`, the fixed cosets of `t` in `W / H` satisfy
`TopB`. -/
def TopHyp (t : ι → G) (par : TopPar) (bad : Prime' K → Prop) : Prop :=
  ∀ v, ¬ bad v → ¬ (ofPrime v).Ds 1 (lapDet Y.ρ t) →
    ∀ (N : Prime' K → ℕ) (l : List (Prime' K)), v ∉ l → ∀ H : Subgroup G, Stable (gen t) H →
      meet (fun w => Y.congAt w (N w)) l ⊓ Y.congAt v 1 ≤ H →
      H ≤ meet (fun w => Y.congAt w (N w)) l →
      TopB (meet (fun w => Y.congAt w (N w)) l) H (gen t) (1 - par.α) par.κ (par.β * logq v)

open scoped Classical in
/-- The cost of the top layer at `v`. -/
def topCost (n : ℕ) (par : TopPar) (a : 𝓞 K) (bad : Prime' K → Prop) (v : Prime' K) (J : ℕ) :
    ℝ :=
  if ordv v a ≠ 0 ∨ bad v then (n * n : ℕ) * logq v
  else if par.β * logq v ≤ log J then par.κ else 0

theorem fixB_at (t : ι → G) {a : 𝓞 K} (ha : a ≠ 0) (hat : (a : K) = lapDet Y.ρ t)
    {par : TopPar} {bad : Prime' K → Prop} (htop : Y.TopHyp t par bad) (N : Prime' K → ℕ)
    (v : Prime' K) (l : List (Prime' K)) (hl : v ∉ l) (H : Subgroup G) (hS : Stable (gen t) H)
    (hN : meet (fun w => Y.congAt w (N w)) l ⊓ Y.congAt v (N v) ≤ H)
    (hH : H ≤ meet (fun w => Y.congAt w (N w)) l) :
    FixB (meet (fun w => Y.congAt w (N w)) l) H (gen t)
      (topCost n par a bad v (H.relIndex (meet (fun w => Y.congAt w (N w)) l)) +
        deepExp n (ordv v a) * logq v +
        (1 - par.α) * log (H.relIndex (meet (fun w => Y.congAt w (N w)) l))) := by
  set W := meet (fun w => Y.congAt w (N w)) l
  have hW : Stable (gen t) W := stable_meet _ _
  have h0 : lapDet (Y.ρv v) t ≠ 0 := by rw [lapDet_ρv, ← hat]; simpa using ha
  have hc : (ofPrime v).Ds (-(ordv v a : ℤ)) (lapDet (Y.ρv v) t)⁻¹ := by
    rw [lapDet_ρv, ← hat]; exact ds_inv_ordv v ha
  have hθ : 0 ≤ 1 - par.α := sub_nonneg.2 par.α_le
  have hle : W ⊓ Y.congAt v 1 ≤ (W ⊓ Y.congAt v 1) ⊔ H ⊓ W := le_sup_left
  refine fixB_local (hρ := Y.int v) (Y.detv v) h0 hc hW hS hH hN hθ ?_
  unfold topCost
  split_ifs with hb hsl
  · refine (fixB_top_triv (hρ := Y.int v) hle).mono ?_
    rw [ofPrime_q]
    have := mul_nonneg hθ (log_relIndex_nonneg ((W ⊓ cg (ofPrime v) (Y.ρv v) (Y.int v) 1) ⊔
      H ⊓ W) W)
    unfold logq; linarith
  · have hnd : ¬ (ofPrime v).Ds 1 (lapDet Y.ρ t) := fun h => hb (Or.inl fun e => by
      rw [← hat, (ofVal_ofPrime v).ds_ord (by simpa using ha), ord_coe v ha] at h
      unfold ordv at e; omega)
    exact (htop v (fun h => hb (Or.inr h)) hnd N l hl _
      ((hW.inf (stable_of_normal _ _)).sup (hS.inf hW)) hle
      (sup_le inf_le_left inf_le_right)).fixB par.κ_nonneg
  · have hnd : ¬ (ofPrime v).Ds 1 (lapDet Y.ρ t) := fun h => hb (Or.inl fun e => by
      rw [← hat, (ofVal_ofPrime v).ds_ord (by simpa using ha), ord_coe v ha] at h
      unfold ordv at e; omega)
    rw [zero_add]
    refine (htop v (fun h => hb (Or.inr h)) hnd N l hl _
      ((hW.inf (stable_of_normal _ _)).sup (hS.inf hW)) hle
      (sup_le inf_le_left inf_le_right)).resolve_right fun h => hsl (h.1.trans ?_)
    have hJ : H.relIndex W ≠ 0 := fun h => relIndex_cg_ne_zero (hρ := Y.int v) (N v) W (by
      rw [← Subgroup.inf_relIndex_left W]; exact Subgroup.relIndex_eq_zero_of_le_left hN h)
    have hJ' : (H ⊓ W).relIndex W ≠ 0 := by rwa [Subgroup.inf_relIndex_right]
    have hle' : H ⊓ W ≤ (W ⊓ Y.congAt v 1) ⊔ H ⊓ W := le_sup_right
    refine log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hJ'
      (Subgroup.relIndex_eq_zero_of_le_left hle' h))) (Nat.cast_le.2 ?_)
    have := Subgroup.relIndex_le_of_le_left hle' hJ'
    rwa [Subgroup.inf_relIndex_right] at this

end LatRep

/-- The primes dividing `M`. -/
def primesOf {M : ℕ} (hM : 0 < M) : Finset (Prime' K) :=
  (Ideal.finite_factors (I := Ideal.span {(M : 𝓞 K)}) (by simpa using hM.ne')).toFinset

theorem ordv_eq_zero {M : ℕ} (hM : 0 < M) {v : Prime' K} (hv : v ∉ primesOf hM) :
    ordv v (M : 𝓞 K) = 0 :=
  multiplicity_eq_zero_of_not_dvd fun h => hv ((Set.Finite.mem_toFinset _).2 h)

theorem log_prod_eq {κ : Type*} (l : List (κ × ℕ)) (h : (l.map Prod.snd).prod ≠ 0) :
    log ((l.map Prod.snd).prod : ℕ) = (l.map fun p => log p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons] at h ⊢
    rw [List.map_cons, List.sum_cons, ← ih (right_ne_zero_of_mul h)]
    simpa using log_split h 1

theorem sum_filter_le {κ : Type*} (l : List κ) (f g : κ → ℝ) (h : ∀ x, 0 ≤ g x) :
    (((l.filter fun x => f x ≤ g x).map f).sum) ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : f x ≤ g x
    · simp [hp]; linarith
    · simp [hp]; linarith [h x]

theorem sum_le_three {κ : Type*} (l : List κ) (f g₁ g₂ g₃ : κ → ℝ)
    (h : ∀ x ∈ l, f x ≤ g₁ x + g₂ x + g₃ x) :
    (l.map f).sum ≤ (l.map g₁).sum + (l.map g₂).sum + (l.map g₃).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem sum_ite_const {κ : Type*} (l : List κ) (p : κ → Prop) [DecidablePred p] (c : ℝ) :
    (l.map fun x => if p x then c else 0).sum = c * (l.filter fun x => p x).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x
    · simp [hp, ih]; ring
    · simp [hp, ih]

open scoped Classical in
theorem cost_le (n : ℕ) (par : TopPar) (a : 𝓞 K) (bad : Prime' K → Prop) (v : Prime' K)
    (J : ℕ) : LatRep.topCost n par a bad v J + deepExp n (ordv v a) * logq v ≤
      3 * (n * n : ℕ) * ((ordv v a : ℝ) * logq v) +
        (n * n : ℕ) * (if bad v then logq v else 0) +
        (if par.β * logq v ≤ log J then par.κ else 0) := by
  have hq := logq_nonneg v
  have hκ := par.κ_nonneg
  have hc : (0 : ℝ) ≤ (n * n : ℕ) * logq v := mul_nonneg (Nat.cast_nonneg _) hq
  have hκ' : (0 : ℝ) ≤ if par.β * logq v ≤ log J then par.κ else 0 := by
    split_ifs; exacts [hκ, le_rfl]
  have hb' : (0 : ℝ) ≤ (n * n : ℕ) * (if bad v then logq v else 0) := by
    split_ifs; exacts [hc, by simp]
  have hd : (deepExp n (ordv v a) : ℝ) * logq v =
      2 * ((n * n : ℕ) * ((ordv v a : ℝ) * logq v)) := by unfold deepExp; push_cast; ring
  rw [hd, mul_assoc]
  unfold LatRep.topCost
  by_cases hc0 : ordv v a = 0
  · simp only [hc0, ne_eq, not_true_eq_false, false_or, Nat.cast_zero, zero_mul, mul_zero,
      add_zero, zero_add]
    by_cases hb : bad v
    · simp only [hb, ite_true]; linarith
    · simp only [hb, ite_false, mul_zero, zero_add]; exact le_rfl
  · have hc1 : (1 : ℝ) ≤ ordv v a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc0
    have := mul_le_mul_of_nonneg_right hc1 hc
    simp only [ne_eq, hc0, not_false_eq_true, true_or, ite_true]
    linarith

namespace LatRep

variable {G : Type*} [Group G] (Y : LatRep K n G) {ι : Type*} [Fintype ι]

/-- **The global level bound**, with the cost of the constant slack left explicit. -/
theorem exists_fixB (t : ι → G) {a : 𝓞 K} (ha : a ≠ 0) (hat : (a : K) = lapDet Y.ρ t)
    {par : TopPar} {bad : Prime' K → Prop} (htop : Y.TopHyp t par bad) {E : ℝ}
    (hE : ∀ s : Finset (Prime' K), (∀ v ∈ s, bad v) → ∑ v ∈ s, logq v ≤ E)
    {M : ℕ} (hM : 0 < M) {H : Subgroup G} (hH : ∀ g, MapsInto Y.L M (Y.ρ g - 1) → g ∈ H)
    (ht : ∀ i, t i ∈ H) :
    ∃ s : Finset (Prime' K), ∑ v ∈ s, par.β * logq v ≤ log H.index ∧
      FixB ⊤ H (gen t) (3 * (n * n : ℕ) * logN a + (n * n : ℕ) * E + par.κ * s.card +
        (1 - par.α) * log H.index) := by
  classical
  let N : Prime' K → ℕ := fun v => ordv v (M : 𝓞 K)
  let Kv : Prime' K → Subgroup G := fun v => Y.congAt v (N v)
  let s₀ : Finset (Prime' K) := primesOf hM
  have hK : ∀ v, (Kv v).index ≠ 0 := fun v => index_cg_ne_zero _
  have hmeet : meet Kv [] ⊓ meet Kv s₀.toList ≤ H := fun g hg => hH g (Y.mapsInto_of_mem hM
    fun v => by
      by_cases hv : v ∈ s₀
      · exact mem_meet.1 hg.2 v (mem_toList.2 hv)
      · rw [ordv_eq_zero hM hv, congAt, cg_zero]; trivial)
  have h0 : H.relIndex (meet Kv []) ≠ 0 := fun h =>
    relIndex_meet_ne_zero hK s₀.toList _ (Subgroup.relIndex_eq_zero_of_le_left
      ((le_inf le_top le_rfl).trans hmeet) h)
  have hS : Stable (gen t) H := stable_of_le ((Subgroup.closure_le H).2
    (Set.range_subset_iff.2 ht))
  have hmain := fixB_chainIdx hK (fun v J => topCost n par a bad v J +
    deepExp n (ordv v a) * logq v) (1 - par.α) s₀.toList s₀.nodup_toList
    (fun v _ l hl H hS hN hH => Y.fixB_at t ha hat htop N v l hl H hS hN hH) [] (by simp) H hS
    hmeet
  have hprod := prod_chainIdx s₀.toList [] h0 hmeet
  have hfst := map_fst_chainIdx (K := Kv) (H := H) s₀.toList []
  rw [meet_nil, Subgroup.relIndex_top_right] at hmain hprod h0

  set l := chainIdx Kv H [] s₀.toList
  have hnd : (l.map Prod.fst).Nodup := hfst ▸ s₀.nodup_toList
  have hsum : ∀ f : Prime' K → ℝ, (l.map fun p => f p.1).sum = ∑ v ∈ s₀, f v := fun f => by
    rw [← sum_map_toList, ← hfst, List.map_map]; rfl
  have hlog : log H.index = (l.map fun p => log p.2).sum := by
    rw [← hprod, log_prod_eq l (hprod ▸ h0)]
  let sl : Prime' K × ℕ → Prop := fun p => par.β * logq p.1 ≤ log p.2
  refine ⟨((l.filter fun p => sl p).map Prod.fst).toFinset, ?_, hmain.mono ?_⟩
  · rw [hlog, List.sum_toFinset _ (hnd.sublist (List.filter_sublist.map _)), List.map_map]
    exact sum_filter_le l (fun p => par.β * logq p.1) (fun p => log p.2) fun _ =>
      log_natCast_nonneg _
  have h1 := sum_ordv_le ha s₀
  have h2 := hE (s₀.filter bad) fun v hv => (mem_filter.1 hv).2
  rw [sum_filter] at h2
  have h3 := sum_le_three l (fun p => topCost n par a bad p.1 p.2 +
      deepExp n (ordv p.1 a) * logq p.1) (fun p => 3 * (n * n : ℕ) * ((ordv p.1 a : ℝ) * logq p.1))
    (fun p => (n * n : ℕ) * (if bad p.1 then logq p.1 else 0))
    (fun p => if sl p then par.κ else 0) fun p _ => cost_le n par a bad p.1 p.2
  rw [hsum fun v => 3 * (n * n : ℕ) * ((ordv v a : ℝ) * logq v),
    hsum fun v => (n * n : ℕ) * (if bad v then logq v else 0), ← mul_sum, ← mul_sum,
    sum_ite_const] at h3
  rw [List.toFinset_card_of_nodup (hnd.sublist (List.filter_sublist.map _)), List.length_map]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * (n * n : ℕ))
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n * n) : (0 : ℝ) ≤ _)
  linarith

end LatRep

/-- The constant slack per prime is absorbed by half of the saving. -/
theorem exists_slack_le (par : TopPar) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (K : Type) [Field K] [NumberField K] (s : Finset (Prime' K)) (J : ℝ),
      ∑ v ∈ s, par.β * logq v ≤ J → par.κ * s.card ≤ B * Module.finrank ℚ K + par.α / 2 * J := by
  have hα := par.α_pos
  have hβ := par.β_pos
  obtain ⟨B, hB, h⟩ := LieArith.mul_card_primes_le par.κ (ε := par.α / 2 * par.β) (by positivity)
  refine ⟨B, hB, fun K _ _ s J hs => ?_⟩
  classical
  have := h K (s.image fun v => v.asIdeal) fun q hq => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hq; exact v.prime
  rw [card_image_of_injective _ HeightOneSpectrum.asIdeal_injective,
    sum_image fun _ _ _ _ e => HeightOneSpectrum.asIdeal_injective e] at this
  rw [← mul_sum] at hs
  have := mul_le_mul_of_nonneg_left hs (half_pos hα).le
  unfold logq at this
  linarith

/-- **The global level bound.** -/
theorem LatRep.exists_level_le (par : TopPar) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (G : Type) [Group G] (Y : LatRep K n G)
      (ι : Type) [Fintype ι] (t : ι → G) (a : 𝓞 K), a ≠ 0 → (a : K) = lapDet Y.ρ t →
      ∀ (bad : Prime' K → Prop) (E : ℝ), Y.TopHyp t par bad →
      (∀ s : Finset (Prime' K), (∀ v ∈ s, bad v) → ∑ v ∈ s, logq v ≤ E) →
      ∀ M : ℕ, 0 < M → ∀ H : Subgroup G, (∀ g, MapsInto Y.L M (Y.ρ g - 1) → g ∈ H) →
      (∀ i, t i ∈ H) →
      FixB ⊤ H (gen t) (B * Module.finrank ℚ K + 3 * (n * n : ℕ) * logN a + (n * n : ℕ) * E +
        (1 - par.α / 2) * log H.index) := by
  obtain ⟨B, hB, h⟩ := exists_slack_le par
  refine ⟨B, hB, fun K _ _ n G _ Y ι _ t a ha hat bad E htop hE M hM H hH ht => ?_⟩
  obtain ⟨s, hs, hf⟩ := Y.exists_fixB t ha hat htop hE hM hH ht
  exact hf.mono (by linarith [h K s _ hs])

/-- The norm of `lapDet`, from bounds on traces. -/
theorem logN_lapDet_le {G ι : Type*} [Group G] [Fintype ι] (ρ : G →* Matrix (Fin n) (Fin n) K)
    (b : Fin n × Fin n → G) (t : ι → G) {a : 𝓞 K} (ha : a ≠ 0) (hat : (a : K) = lapDet ρ t)
    (hb : (gramT fun i => ρ (b i)).det ≠ 0) (hint : ∀ i j, IsIntegral ℤ (ρ (b i * b j)).trace)
    (s : (K →+* ℂ) → ℝ) (hs : ∀ σ, 0 ≤ s σ)
    (h : ∀ σ, ∀ w ∈ lapWords b t, ‖σ (ρ w).trace‖ ≤ exp (s σ)) :
    logN a ≤ Module.finrank ℚ K * lapConst n (Fintype.card ι) + (n * n * 2 : ℕ) * ∑ σ, s σ := by
  let D : Matrix (Fin n × Fin n) (Fin n × Fin n) (𝓞 K) := Matrix.of fun i j => ⟨_, hint i j⟩
  have hD : ((D.det : 𝓞 K) : K) = (gramT fun i => ρ (b i)).det := by
    change algebraMap (𝓞 K) K D.det = _
    rw [RingHom.map_det]; congr 1; ext i j
    exact congrArg trace (map_mul ρ _ _)
  have hD0 : D.det ≠ 0 := fun e => hb (by rw [← hD, e]; simp)
  have h1 := one_le_norm_prod_emb hD0
  have h2 : (∏ σ : K →+* ℂ, ‖σ (D.det : K)‖) * ∏ σ : K →+* ℂ, ‖σ (a : K)‖ ≤
      exp (∑ σ : K →+* ℂ, (lapConst n (Fintype.card ι) + (n * n * 2 : ℕ) * s σ)) := by
    rw [← prod_mul_distrib, exp_sum, hD, hat]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun σ _ =>
      norm_lapDet_mul_le ρ b t σ (hs σ) (h σ)
  have h3 := one_le_norm_prod_emb ha
  rw [sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card, nsmul_eq_mul,
    ← mul_sum] at h2
  rw [logN, ← norm_prod_emb, log_le_iff_le_exp (by linarith)]
  nlinarith

end

end LevelTheory
