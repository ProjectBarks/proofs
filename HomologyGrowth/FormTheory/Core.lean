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

public import HomologyGrowth.FormTheory.RealSig
public import HomologyGrowth.FormTheory.Cong

@[expose] public section

/-!
# From a norm-one `S`-unit in an embedded field to an element of `Γ_U`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField

noncomputable section

/-! ### Clearing denominators -/

/-- A common multiple for finitely many conditions stable under taking multiples. -/
theorem common_mult {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hP : ∀ i n k, P i n → P i (n * k)) (h : ∀ i ∈ s, ∃ n, n ≠ 0 ∧ P i n) :
    ∃ n, n ≠ 0 ∧ ∀ i ∈ s, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn, hn'⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨k, hk, hk'⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨n * k, mul_ne_zero hn hk, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [mul_comm]; exact hP _ _ _ hk'
    · exact hP _ _ _ (hn' i hi)

section Clear

variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]

theorem coe_smul_mem {L : Submodule (𝓞 F) V} (a : 𝓞 F) {x : V} (hx : x ∈ L) :
    (a : F) • x ∈ L := by
  rw [show (a : F) = algebraMap (𝓞 F) F a from rfl, algebraMap_smul]; exact L.smul_mem a hx

theorem exists_nat_mem {L : Submodule (𝓞 F) V} (hL : span F (L : Set V) = ⊤) (x : V) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ L := by
  have hx : x ∈ span F (L : Set V) := hL ▸ mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨k, hk, hy⟩ := hy
    refine ⟨n * k, mul_ne_zero hn hk, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hx k
    · rw [mul_smul]; exact nsmul_mem hy n
  | smul c x _ hx =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨y, hy, hint⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
    refine ⟨n * y.natAbs, mul_ne_zero hn (Int.natAbs_ne_zero.mpr hy), ?_⟩
    have h1 : ((y.natAbs : ℤ) • c) • n • x ∈ L := by
      rcases Int.natAbs_eq y with e | e
      · rw [← e]; exact coe_smul_mem ⟨y • c, hint⟩ hx
      · have : (y.natAbs : ℤ) • c = -(y • c) := by rw [← neg_smul]; congr 1; omega
        rw [this, neg_smul]; exact neg_mem (coe_smul_mem ⟨y • c, hint⟩ hx)
    rwa [natCast_zsmul, smul_comm, smul_assoc, ← mul_smul] at h1

theorem exists_nat_mem_fg {L M : Submodule (𝓞 F) V} (hL : span F (L : Set V) = ⊤)
    (hM : M.FG) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ M, n • x ∈ L := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨n, hn, h⟩ := common_mult s (fun x n ↦ n • x ∈ L)
    (fun x n k h ↦ by rw [mul_comm, mul_smul]; exact nsmul_mem h k)
    (fun x _ ↦ exists_nat_mem hL x)
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact L.smul_mem c hx

end Clear

/-! ### Embedded fields -/

variable (X : Sp) [Eps X]

/-- An embedding of a field `K` with involution `σ` into the endomorphisms of a subspace of
`U`, intertwining `σ` with the adjoint involution, and with an element `J` realizing `σ` by
conjugation. -/
structure Emb (U : X.Sub) (K : Type) [Field K] [Algebra X.F K] where
  σ : K ≃+* K
  σ_σ : ∀ x, σ (σ x) = x
  ρ : K →ₗ[X.F] EndV X.D X.m
  ρ_mul : ∀ x y, ρ (x * y) = ρ x * ρ y
  ne : ρ 1 ≠ 0
  adj : ∀ z x y, (fm X).h (ρ z x) y = (fm X).h x (ρ (σ z) y)
  supp : ∀ x, ρ 1 x ∈ U
  J : EndV X.D X.m
  J_unit : IsUnit J
  J_comm : ∀ z, J * ρ z = ρ (σ z) * J

namespace Emb

variable {X} {U : X.Sub} {K : Type} [Field K] [NumberField K] [Algebra X.F K] (T : Emb X U K)

/-- The endomorphism acting by `z` on the support and trivially elsewhere. -/
def ext (z : K) : EndV X.D X.m := 1 + T.ρ (z - 1)

theorem ext_mul (z w : K) : T.ext (z * w) = T.ext z * T.ext w := by
  unfold ext
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ← T.ρ_mul,
    show z * w - 1 = (w - 1) + ((z - 1) + (z - 1) * (w - 1)) by ring, map_add, map_add, add_assoc]

theorem ext_one : T.ext 1 = 1 := by simp [ext]

theorem ext_pow (z : K) (n : ℕ) : T.ext (z ^ n) = T.ext z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ext_one]
  | succ n ih => rw [pow_succ, pow_succ, ext_mul, ih]

theorem ext_inj {z : K} (h : T.ext z = 1) : z = 1 := by
  have h1 : T.ρ (z - 1) = 0 := by simpa [ext] using h
  by_contra hz
  apply T.ne
  rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hz), T.ρ_mul, h1, zero_mul]

theorem ext_perp {z : K} {x : X.V} (hx : x ∈ (fm X).perp U) (ha : (fm X).Aniso) :
    T.ext z x = x := by
  have h0 : T.ρ 1 x = 0 := ha _ (by
    rw [T.adj, map_one]; exact hx _ (T.supp _))
  have : T.ρ (z - 1) x = 0 := by
    rw [← mul_one (z - 1), T.ρ_mul, mul_apply_eq_comp, h0, map_zero]
  rw [ext, LinearMap.add_apply, this, add_zero, one_apply_eq_self]

theorem ext_isom {z : K} (hz : z * T.σ z = 1) (x y : X.V) :
    (fm X).h (T.ext z x) (T.ext z y) = (fm X).h x y := by
  have hadj : ∀ x y, (fm X).h (T.ext z x) y = (fm X).h x (T.ext (T.σ z) y) := by
    intro x y
    rw [ext, ext, LinearMap.add_apply, LinearMap.add_apply, Form.add_left, Form.add_right,
      T.adj, map_sub, map_one]; rfl
  rw [hadj, ← mul_apply_eq_comp, ← ext_mul, mul_comm, hz, ext_one, one_apply_eq_self]

theorem det_ext {z : K} (hz : z * T.σ z = 1) (φ : Splitting X.E X.D X.d X.m) :
    (φ (ofEnd (T.ext (z ^ 2)))).det = 1 := by
  let δ : EndV X.D X.m →* AlgebraicClosure X.E :=
    { toFun := fun f ↦ (φ (ofEnd f)).det
      map_one' := by rw [ofEnd_one, map_one, Matrix.det_one]
      map_mul' := fun f g ↦ by rw [ofEnd_mul, map_mul, Matrix.det_mul] }
  change δ _ = 1
  have hJ : T.J * T.ext z = T.ext (T.σ z) * T.J := by
    rw [ext, ext, mul_add, add_mul, mul_one, one_mul, T.J_comm, map_sub, map_one]
  have h1 : δ (T.ext z) = δ (T.ext (T.σ z)) := by
    have := congrArg δ hJ
    rw [map_mul, map_mul, mul_comm] at this
    exact (T.J_unit.map δ).mul_right_cancel this
  have h2 : δ (T.ext z) * δ (T.ext (T.σ z)) = 1 := by
    rw [← map_mul, ← ext_mul, hz, ext_one, map_one]
  rw [ext_pow, map_pow, sq]
  rwa [← h1] at h2

theorem exists_bound {L : Submodule (𝓞 X.F) X.V} (hfg : L.FG) (hL : span X.F (L : Set X.V) = ⊤) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (w : 𝓞 K), ∀ x ∈ L, N • T.ρ (algebraMap (𝓞 K) K w) x ∈ L := by
  classical
  let b := RingOfIntegers.basis K
  let f : K → X.V →ₗ[𝓞 X.F] X.V := fun w ↦ ((T.ρ w).restrictScalars X.F).restrictScalars (𝓞 X.F)
  obtain ⟨N, hN, h⟩ := common_mult Finset.univ
    (fun i n ↦ ∀ x ∈ L, n • T.ρ (algebraMap (𝓞 K) K (b i)) x ∈ L)
    (fun i n k h x hx ↦ by rw [mul_comm, mul_smul]; exact nsmul_mem (h x hx) k)
    (fun i _ ↦ by
      obtain ⟨n, hn, h⟩ := exists_nat_mem_fg hL (hfg.map (f (algebraMap (𝓞 K) K (b i))))
      exact ⟨n, hn, fun x hx ↦ h _ ⟨x, hx, rfl⟩⟩)
  refine ⟨N, hN, fun w x hx ↦ ?_⟩
  rw [← b.sum_repr w, map_sum, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_comm]
  exact zsmul_mem (h i (Finset.mem_univ i) x hx) _

theorem suppIn_pow {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)} {a : 𝓞 F}
    (ha : SuppIn S a) (n : ℕ) : SuppIn S (a ^ n) :=
  ⟨pow_ne_zero n ha.1, fun v hv ↦ ha.2 v (v.isPrime.mem_of_pow_mem n hv)⟩

theorem suppIn_mul {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)} {a b : 𝓞 F}
    (ha : SuppIn S a) (hb : SuppIn S b) : SuppIn S (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun v hv ↦ (v.isPrime.mem_or_mem hv).elim (ha.2 v) (hb.2 v)⟩

/-- The automorphism `T.ext z` for `z ≠ 0`. -/
def aut {z : K} (hz : z ≠ 0) : AutV X.D X.m :=
  LinearEquiv.ofLinearMap (T.ext z) (T.ext z⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← ext_mul, mul_inv_cancel₀ hz, ext_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← ext_mul, inv_mul_cancel₀ hz, ext_one]; rfl)

/-- An `S`-unit of norm one and infinite order in `K` yields an element of infinite order
in `Γ_U`. -/
theorem exists_inU (ha : X.h.Aniso) {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp}
    (hΓ : X.Arith S Γ) {π : 𝓞 X.F} (hπ : SuppIn S π) {α β : 𝓞 K} {z : K}
    (hz : z * T.σ z = 1) (hinf : ¬ IsOfFinOrder z)
    (hα : algebraMap (𝓞 K) K α = algebraMap X.F K π * z)
    (hβ : algebraMap (𝓞 K) K β * z = algebraMap X.F K π) :
    ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g := by
  obtain ⟨L, hfg, hL, hcomm⟩ := hΓ
  obtain ⟨N, hN, hNL⟩ := T.exists_bound hfg hL
  set p : 𝓞 K := algebraMap (𝓞 X.F) (𝓞 K) π with hpdef
  have hp : algebraMap (𝓞 K) K p = algebraMap X.F K π := rfl
  have hπ' : algebraMap X.F K π ≠ 0 := by simpa using hπ.1
  have hp0 : p ≠ 0 := fun h ↦ hπ' (by rw [← hp, h, map_zero])
  obtain ⟨k, hk, w, ⟨j, y, hy⟩, hw⟩ := exists_pow_cong hp0 (hα.trans (by rw [hp]))
    (hβ.trans hp.symm) N hN
  rw [hp] at hy
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  set u : K := (z ^ k) ^ 2 with hu
  have hu1 : u * T.σ u = 1 := by rw [hu, map_pow, map_pow, ← mul_pow, ← mul_pow, hz]; simp
  have hu0 : u ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hz0)
  have hloc : ∀ v : K, (∃ w : K, Loc p w ∧ v - 1 = N * w) → ∀ x, InLS S L x →
      InLS S L (T.ext v x) := by
    rintro v ⟨w, ⟨j, y, hy⟩, hw⟩ x ⟨a, ha, hax⟩
    rw [hp] at hy
    refine ⟨(π ^ j) * a, suppIn_mul (suppIn_pow hπ j) ha, ?_⟩
    have e : ((π ^ j : 𝓞 X.F) : X.F) • T.ρ (v - 1) ((a : X.F) • x) =
        N • T.ρ (algebraMap (𝓞 K) K y) ((a : X.F) • x) := by
      have e0 : ((π ^ j : 𝓞 X.F) : X.F) • (v - 1) = N • algebraMap (𝓞 K) K y := by
        rw [hy, hw, Algebra.smul_def, nsmul_eq_mul]; push_cast; ring
      rw [← LinearMap.smul_apply, ← map_smul, e0, map_nsmul, LinearMap.smul_apply]
    have e2 : (((π ^ j) * a : 𝓞 X.F) : X.F) • T.ext v x =
        ((π ^ j : 𝓞 X.F) : X.F) • ((a : X.F) • x) +
          ((π ^ j : 𝓞 X.F) : X.F) • T.ρ (v - 1) ((a : X.F) • x) := by
      rw [LinearMap.map_smul_of_tower, ext, LinearMap.add_apply, one_apply_eq_self, smul_add]
      push_cast; rw [mul_smul, mul_smul]
    rw [e2, e]
    exact add_mem (coe_smul_mem _ hax) (hNL y _ hax)
  have l1 : Loc p w := ⟨j, y, by rw [hp, hy]⟩
  have l2 : Loc p (z ^ k) := Loc.pow ⟨1, α, by rw [pow_one, hp]; exact hα⟩ k
  have l3 : Loc p (T.σ z ^ k) := Loc.pow ⟨1, β, by
    rw [pow_one, hp, ← hβ, mul_assoc, hz, mul_one]⟩ k
  have eu : u - 1 = N * ((z ^ k + 1) * w) := by
    rw [hu]; linear_combination (z ^ k + 1) * hw
  have lu : Loc p ((z ^ k + 1) * w) := by
    have := (l2.sub (Loc.coe p (-1))).mul l1
    rwa [map_neg, map_one, sub_neg_eq_add] at this
  have eu' : T.σ u - 1 = N * (0 - (T.σ z ^ k) ^ 2 * ((z ^ k + 1) * w)) := by
    have : T.σ u = (T.σ z ^ k) ^ 2 := by rw [hu, map_pow, map_pow]
    rw [← this]; linear_combination -T.σ u * eu + hu1
  have lu' := (Loc.coe p 0).sub ((l3.pow 2).mul lu)
  rw [map_zero] at lu'
  have hG : ofAut (T.aut hu0) ∈ G X.E X.d X.h := by
    rw [mem_G]
    refine ⟨(toAut_mem_isom X.h Eps.cases).mp ?_, fun φ ↦ T.det_ext ?_ φ⟩
    · rw [toAut_ofAut]; exact T.ext_isom hu1
    · rw [map_pow, ← mul_pow, hz, one_pow]
  let g : X.Grp := ⟨_, hG⟩
  have hg : ∀ x, X.mv g x = T.ext u x := fun x ↦ ofEnd_mulVec _ x
  have hg' : ∀ x, X.mv g⁻¹ x = T.ext (T.σ u) x := fun x ↦ by
    rw [← inv_eq_of_mul_eq_one_right hu1]; exact ofEnd_mulVec (T.ext u⁻¹) x
  have hstab : g ∈ stab (G X.E X.d X.h) S L := fun x hx ↦ by
    change InLS S L (X.mv g x) ∧ InLS S L (X.mv g⁻¹ x)
    rw [hg, hg']
    exact ⟨hloc u ⟨_, lu, eu⟩ x hx, hloc _ ⟨_, lu', eu'⟩ x hx⟩
  have := hcomm.1
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero (H := Γ) (K := stab (G X.E X.d X.h) S L)) hstab
  have hpow : ∀ (n : ℕ) x, X.mv (g ^ n) x = T.ext (u ^ n) x := by
    intro n x
    induction n with
    | zero => rw [pow_zero, pow_zero, ext_one, Sp.mv_one]; rfl
    | succ n ih => rw [pow_succ', pow_succ', Sp.mv_mul, ih, hg, ext_mul]; rfl
  refine ⟨g ^ n, ⟨hmem.1, fun x hx ↦ ?_⟩, fun hfin ↦ hinf ?_⟩
  · rw [hpow]; exact T.ext_perp (mem_perp_iff.mpr hx) (toForm_aniso X.h _ ha)
  · obtain ⟨r, hr, hr1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have : T.ext ((u ^ n) ^ r) = 1 := LinearMap.ext fun x ↦ by
      rw [← pow_mul, ← hpow, pow_mul, hr1, Sp.mv_one]; rfl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 2 * n * r, by positivity, ?_⟩
    rw [pow_mul, pow_mul, pow_mul]; exact T.ext_inj this

end Emb

end

end FormTheory
