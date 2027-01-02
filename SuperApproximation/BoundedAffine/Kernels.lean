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

public import SuperApproximation.Bounded.First

/-!
# The congruence kernels of the affine model

`σ g` and `v g` over `ℤ[1/q₀]`, the families `M.kH` and `M.kA`, and the calculus of
vectors modulo `q`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Divisibility of vectors -/

section Vec
variable {q₀ D m k q r : ℕ}

theorem dv_svec_iff {x : SVec q₀ D} : Dv q x ↔ ∀ i, Dv q (x i) := by
  constructor
  · rintro ⟨y, rfl⟩ i; exact ⟨y i, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

theorem dv_iff_dvdV {x : SVec q₀ D} : Dv q x ↔ DvdV q₀ q (sqv x) :=
  dv_svec_iff.trans (forall_congr' fun _ => dv_iff_dvdS)

theorem dv_iff_rv (hq : q ∈ moduli q₀) (x : SVec q₀ D) : Dv q x ↔ rv q x = 0 := by
  rw [dv_svec_iff, funext_iff]
  exact forall_congr' fun i => dv_sint_iff hq (x i)

theorem rv_eq_iff_dv (hq : q ∈ moduli q₀) (x y : SVec q₀ D) :
    rv q x = rv q y ↔ Dv q (x - y) := by
  rw [dv_iff_rv hq, rv_sub hq.2, sub_eq_zero]

theorem dv_mul_of_coprime_v {x : SVec q₀ D} (hq : 0 < q) (hr : 0 < r) (h : q.Coprime r)
    (h1 : Dv q x) (h2 : Dv r x) : Dv (q * r) x :=
  dv_svec_iff.2 fun i => dv_mul_of_coprime hq hr h (dv_svec_iff.1 h1 i) (dv_svec_iff.1 h2 i)

theorem dv_of_nsmul_v (hm : 0 < m) {x : SVec q₀ D} (h : Dv (m * k) (m • x)) : Dv k x :=
  dv_svec_iff.2 fun i => dv_of_nsmul hm (dv_svec_iff.1 h i)

theorem Dv.mulVec {A : SMat q₀ D} {x : SVec q₀ D} (hA : Dv m A) (hx : Dv k x) :
    Dv (m * k) (A *ᵥ x) := by
  obtain ⟨A, rfl⟩ := hA; obtain ⟨x, rfl⟩ := hx
  exact ⟨A *ᵥ x, by rw [smul_mulVec, mulVec_smul, _root_.smul_smul]⟩

theorem Dv.mulVec_left (A : SMat q₀ D) {x : SVec q₀ D} (hx : Dv k x) : Dv k (A *ᵥ x) := by
  simpa using (Dv.one A).mulVec hx

theorem Dv.mulVec_right {A : SMat q₀ D} (hA : Dv m A) (x : SVec q₀ D) : Dv m (A *ᵥ x) := by
  simpa using hA.mulVec (Dv.one x)

/-- If `A ≡ 1` modulo `m` and `x` is divisible by `k`, then `A x ≡ x` modulo `m k`. -/
theorem dv_mulVec_sub {A : SMat q₀ D} {x : SVec q₀ D} (hA : Dv m (A - 1)) (hx : Dv k x) :
    Dv (m * k) (A *ᵥ x - x) := by
  simpa [sub_mulVec] using hA.mulVec hx

theorem dv_mulVec_sub' {A : SMat q₀ D} (hA : Dv m (A - 1)) (x : SVec q₀ D) :
    Dv m (A *ᵥ x - x) := by
  simpa using dv_mulVec_sub hA (Dv.one x)

theorem sqv_add (x y : SVec q₀ D) : sqv (x + y) = sqv x + sqv y := rfl
theorem sqv_neg (x : SVec q₀ D) : sqv (-x) = -sqv x := rfl
theorem sqv_zero : sqv (0 : SVec q₀ D) = 0 := rfl

theorem sqv_sum {ι : Type*} (s : Finset ι) (f : ι → SVec q₀ D) :
    sqv (∑ i ∈ s, f i) = ∑ i ∈ s, sqv (f i) := by
  ext j; simp [sqv]

theorem rv_sum {ι : Type*} (hr : r.Coprime q₀) (s : Finset ι) (f : ι → SVec q₀ D) :
    rv r (∑ i ∈ s, f i) = ∑ i ∈ s, rv r (f i) := by
  simp only [rv_eq hr]; ext j; simp

theorem rv_nsmul (hr : r.Coprime q₀) (n : ℕ) (x : SVec q₀ D) : rv r (n • x) = n • rv r x := by
  rw [rv_eq hr, rv_eq hr]; ext j; simp

theorem ldV_iff_dv (hr : r ∈ moduli q₀) (x : SVec q₀ D) : LdV r r (sqv x) ↔ Dv r x :=
  dv_svec_iff.trans (forall_congr' fun i => (ld_iff_dv hr (x i)).symm) |>.symm

/-- `⁅g, h⁆ - 1` in any monoid homomorphism to a ring. -/
theorem hom_comm_sub {G R : Type*} [Group G] [Ring R] (f : G →* R) (g h : G) : f ⁅g, h⁆ - 1 =
    ((f g - 1) * (f h - 1) - (f h - 1) * (f g - 1)) * (f g⁻¹ * f h⁻¹) := by
  have hi : ∀ g, f g * f g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have e : f g * f h * (f g⁻¹ * f h⁻¹) = f ⁅g, h⁆ := by
    simp only [commutatorElement_def, map_mul, mul_assoc]
  have e' : f h * f g * (f g⁻¹ * f h⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (f g), hi, one_mul, hi]
  have e'' : (f g - 1) * (f h - 1) - (f h - 1) * (f g - 1) = f g * f h - f h * f g := by
    noncomm_ring
  rw [e'', sub_mul, e, e']

theorem dv_hom_comm {G R : Type*} [Group G] [Ring R] (f : G →* R) {g h : G}
    (hg : Dv m (f g - 1)) (hh : Dv k (f h - 1)) : Dv (m * k) (f ⁅g, h⁆ - 1) := by
  rw [hom_comm_sub]
  exact ((hg.mul hh).sub (mul_comm k m ▸ hh.mul hg)).mul_right _

theorem dv_hom_inv {G R : Type*} [Group G] [Ring R] (f : G →* R) {g : G}
    (hg : Dv m (f g - 1)) : Dv m (f g⁻¹ - 1) := by
  have : f g⁻¹ - 1 = -(f g⁻¹ * (f g - 1)) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]
  rw [this]; exact (hg.mul_left _).neg

theorem dv_hom_mul {G R : Type*} [Group G] [Ring R] (f : G →* R) {g h : G}
    (hg : Dv m (f g - 1)) (hh : Dv m (f h - 1)) : Dv m (f (g * h) - 1) := by
  have := (hg.mul_right (f h)).add hh
  rwa [sub_mul, one_mul, sub_add_sub_cancel, ← map_mul] at this

theorem dv_hom_conj {G R : Type*} [Group G] [Ring R] (f : G →* R) {g : G}
    (hg : Dv m (f g - 1)) (u : G) : Dv m (f (u * g * u⁻¹) - 1) := by
  have := (hg.mul_left (f u)).mul_right (f u⁻¹)
  rwa [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel,
    map_one] at this

/-- The index of the kernel of a matrix representation modulo `q`. -/
theorem index_ker_le {G : Type*} [Group G] (hq : 0 < q) (f : G →* RMat q D) :
    f.toHomUnits.ker.index ≤ q ^ (D ^ 2) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [Subgroup.index_ker]
  refine (Nat.card_le_card_of_injective (fun x : f.toHomUnits.range =>
    ((x : (RMat q D)ˣ) : RMat q D)) fun x y h => Subtype.ext (Units.ext h)).trans ?_
  change Nat.card (Fin D → Fin D → ZMod q) ≤ _
  simp [← pow_mul, sq]

theorem mem_ker_units {G : Type*} [Group G] {R : Type*} [Monoid R] (f : G →* R) (g : G) :
    g ∈ f.toHomUnits.ker ↔ f g = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; rfl

end Vec

/-! ### The affine model over `ℤ[1/q₀]` -/

section Model
variable {q₀ d q r m k : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- `σ g` over `ℤ[1/q₀]`. -/
def sS : gen Ω →* SMat q₀ M.n where
  toFun g := liftMat (M.S g) fun i j => (M.σ_int g i j).1
  map_one' := sqm_inj (M.S_one.trans (map_one _).symm)
  map_mul' g h := sqm_inj ((M.S_mul g h).trans (map_mul (sqm q₀ M.n) (liftMat (M.S g) fun i j => (M.σ_int g i j).1)
    (liftMat (M.S h) fun i j => (M.σ_int h i j).1)).symm)

theorem sqm_sS (g : gen Ω) : sqm q₀ _ (sS M g) = M.S g := rfl

/-- `v g` over `ℤ[1/q₀]`. -/
def sV (g : gen Ω) : SVec q₀ M.n := fun i => ⟨M.v g i, M.v_int g i⟩

theorem sqv_sV (g : gen Ω) : sqv (sV M g) = M.v g := rfl

theorem sV_mul (g h : gen Ω) : sV M (g * h) = sV M g + sS M g *ᵥ sV M h :=
  sqv_inj (by rw [sqv_add, sqv_mulVec]; exact M.v_mul g h)

theorem sV_one : sV M 1 = 0 := sqv_inj M.v_one

theorem sV_inv (g : gen Ω) : sV M g⁻¹ = -(sS M g⁻¹ *ᵥ sV M g) :=
  sqv_inj (by rw [sqv_neg, sqv_mulVec]; exact M.v_inv g)

theorem sV_conj (u g : gen Ω) :
    sV M (u * g * u⁻¹) = sS M u *ᵥ sV M g - (sS M (u * g * u⁻¹) - 1) *ᵥ sV M u := by
  have e : sS M (u * g * u⁻¹) = sS M u * sS M g * sS M u⁻¹ := by rw [map_mul, map_mul]
  rw [sV_mul, sV_mul, sV_inv, e, map_mul, sub_mulVec, one_mulVec, mulVec_neg, mulVec_mulVec]
  abel

theorem sV_comm (g h : gen Ω) : sV M ⁅g, h⁆ =
    (sS M g - sS M ⁅g, h⁆) *ᵥ sV M h - (sS M (g * h * g⁻¹) - 1) *ᵥ sV M g := by
  rw [commutatorElement_def, sV_mul, sV_conj, sV_inv, sub_mulVec (sS M g), mulVec_neg,
    mulVec_mulVec, ← map_mul]
  abel

theorem sV_inv_mul (g h : gen Ω) : sV M (g⁻¹ * h) = sS M g⁻¹ *ᵥ (sV M h - sV M g) := by
  rw [sV_mul, sV_inv, mulVec_sub]; abel

/-- Reduction of `σ` modulo `q`. -/
def sred (hq : q.Coprime q₀) : gen Ω →* RMat q M.n := (smod hq).toMonoidHom.comp (sS M)

theorem sred_apply (hq : q.Coprime q₀) (g : gen Ω) : sred M hq g = smod hq (sS M g) := rfl

theorem red_eq_sred (hq : q.Coprime q₀) (g : gen Ω) : red q (M.σ g) = sred M hq g := rfl

/-! ### The Levi kernels -/

theorem mem_kH (hq : q ∈ moduli q₀) (g : gen Ω) :
    g ∈ M.kH q ↔ g ∈ M.ker q ∧ sred M hq.2 g = 1 := M.mem_kH q hq g

theorem kH_le (hq : q ∈ moduli q₀) : M.kH q ≤ M.ker q := fun g hg => ((mem_kH M hq g).1 hg).1

theorem dv_sS (hq : q ∈ moduli q₀) {g : gen Ω} (hg : g ∈ M.kH q) : Dv q (sS M g - 1) := by
  rw [← smod_eq_iff hq, map_one]; exact ((mem_kH M hq g).1 hg).2

theorem mem_kH_dv (hq : q ∈ moduli q₀) (g : gen Ω) :
    g ∈ M.kH q ↔ g ∈ M.ker q ∧ Dv q (sS M g - 1) := by
  rw [mem_kH M hq, ← smod_eq_iff hq, map_one]; rfl

theorem kH_eq (hq : q ∈ moduli q₀) : M.kH q = M.ker q ⊓ (sred M hq.2).toHomUnits.ker := by
  ext g; rw [mem_kH M hq, Subgroup.mem_inf, mem_ker_units]

theorem kH_normal (hq : q ∈ moduli q₀) : (M.kH q).Normal := by
  have := mker_normal M.toModel hq
  rw [kH_eq M hq]; infer_instance

theorem kH_fin (hq : q ∈ moduli q₀) : (M.kH q).FiniteIndex := by
  have : NeZero q := ⟨hq.1.ne'⟩
  have := mker_fin M.toModel hq
  rw [kH_eq M hq]; infer_instance

theorem kH_anti (hq : q ∈ moduli q₀) (hr : r ∣ q) : M.kH q ≤ M.kH r := fun g hg =>
  (mem_kH_dv M (mem_moduli_of_dvd hq hr) g).2
    ⟨mker_anti M.toModel hq hr (kH_le M hq hg), (dv_sS M hq hg).of_dvd hr⟩

theorem kH_crt (hq : q ∈ moduli q₀) (hr : r ∈ moduli q₀) (h : q.Coprime r) :
    M.kH q ⊓ M.kH r ≤ M.kH (q * r) := fun g hg =>
  (mem_kH_dv M (mul_mem_moduli hq hr) g).2
    ⟨mker_crt M.toModel hq hr h ⟨kH_le M hq hg.1, kH_le M hr hg.2⟩,
      dv_smat_iff.2 fun i j => dv_mul_of_coprime hq.1 hr.1 h
        (dv_smat_iff.1 (dv_sS M hq hg.1) i j) (dv_smat_iff.1 (dv_sS M hr hg.2) i j)⟩

theorem kH_size (hq : q ∈ moduli q₀) : (M.kH q).index ≤ q ^ (M.𝔤.D ^ 2 + M.n ^ 2) := by
  rw [kH_eq M hq, pow_add]
  exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (mker_size M.toModel hq)
    (index_ker_le hq.1 _))

theorem kH_comm (hm : m ∈ moduli q₀) (hk : k ∈ moduli q₀) {g h : gen Ω}
    (hg : g ∈ M.kH m) (hh : h ∈ M.kH k) : ⁅g, h⁆ ∈ M.kH (m * k) :=
  (mem_kH_dv M (mul_mem_moduli hm hk) _).2
    ⟨mker_comm M.toModel hm hk (kH_le M hm hg) (kH_le M hk hh),
      dv_hom_comm _ (dv_sS M hm hg) (dv_sS M hk hh)⟩

theorem sred_eq_iff (hq : q ∈ moduli q₀) (g h : gen Ω) :
    sred M hq.2 g = sred M hq.2 h ↔ Dv q (sS M (g⁻¹ * h) - 1) := by
  rw [← smod_eq_iff hq, map_one]
  change _ ↔ sred M hq.2 (g⁻¹ * h) = 1
  rw [← mem_ker_units, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, Units.ext_iff]; rfl

theorem sred_congr (hq : q ∈ moduli q₀) {g h : gen Ω} (e : g⁻¹ * h ∈ M.kH q) :
    sred M hq.2 g = sred M hq.2 h := (sred_eq_iff M hq g h).2 (dv_sS M hq e)

/-! ### The affine kernels -/

theorem mem_kA (hq : q ∈ moduli q₀) (g : gen Ω) :
    g ∈ M.kA q ↔ g ∈ M.kH q ∧ Dv q (sV M g) := by
  rw [M.mem_kA q hq, dv_iff_dvdV]; rfl

theorem kA_le (hq : q ∈ moduli q₀) : M.kA q ≤ M.kH q := fun g hg => ((mem_kA M hq g).1 hg).1

theorem dv_sV (hq : q ∈ moduli q₀) {g : gen Ω} (hg : g ∈ M.kA q) : Dv q (sV M g) :=
  ((mem_kA M hq g).1 hg).2

theorem kA_normal (hq : q ∈ moduli q₀) : (M.kA q).Normal := ⟨fun g hg u => by
  obtain ⟨h1, h2⟩ := (mem_kA M hq g).1 hg
  refine (mem_kA M hq _).2 ⟨(kH_normal M hq).conj_mem g h1 u, ?_⟩
  rw [sV_conj]
  exact (h2.mulVec_left _).sub ((dv_hom_conj _ (dv_sS M hq h1) u).mulVec_right _)⟩

theorem dv_sV_inv_mul_iff (g h : gen Ω) :
    Dv q (sV M (g⁻¹ * h)) ↔ Dv q (sV M h - sV M g) := by
  rw [sV_inv_mul]
  refine ⟨fun H => ?_, fun H => H.mulVec_left _⟩
  have := H.mulVec_left (sS M g)
  rwa [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec] at this

theorem mem_kA_inv_mul (hq : q ∈ moduli q₀) (g h : gen Ω) :
    g⁻¹ * h ∈ M.kA q ↔ g⁻¹ * h ∈ M.kH q ∧ rv q (sV M g) = rv q (sV M h) := by
  rw [mem_kA M hq, dv_sV_inv_mul_iff, eq_comm, rv_eq_iff_dv hq]

/-- The coset of `g` modulo `kA q` is determined by its coset modulo `kH q` and its vector. -/
theorem kA_inj (hq : q ∈ moduli q₀) : Function.Injective fun x : gen Ω ⧸ M.kA q =>
    ((QuotientGroup.mk x.out : gen Ω ⧸ M.kH q), rv q (sV M x.out)) := by
  intro x y e
  rw [Prod.mk.injEq, QuotientGroup.eq, ← mem_kA_inv_mul M hq, ← QuotientGroup.eq,
    QuotientGroup.out_eq', QuotientGroup.out_eq'] at e
  exact e

theorem kA_fin (hq : q ∈ moduli q₀) : (M.kA q).FiniteIndex := by
  have : NeZero q := ⟨hq.1.ne'⟩
  have := kH_fin M hq
  have := Finite.of_injective _ (kA_inj M hq)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem kA_size (hq : q ∈ moduli q₀) :
    (M.kA q).index ≤ q ^ (M.𝔤.D ^ 2 + M.n ^ 2 + M.n) := by
  have : NeZero q := ⟨hq.1.ne'⟩
  have := kH_fin M hq
  refine (Nat.card_le_card_of_injective _ (kA_inj M hq)).trans ?_
  rw [Nat.card_prod, card_rvec hq.1.ne', pow_add]
  exact Nat.mul_le_mul_right _ (kH_size M hq)

theorem kA_anti (hq : q ∈ moduli q₀) (hr : r ∣ q) : M.kA q ≤ M.kA r := fun g hg =>
  (mem_kA M (mem_moduli_of_dvd hq hr) g).2
    ⟨kH_anti M hq hr (kA_le M hq hg), (dv_sV M hq hg).of_dvd hr⟩

theorem kA_crt (hq : q ∈ moduli q₀) (hr : r ∈ moduli q₀) (h : q.Coprime r) :
    M.kA q ⊓ M.kA r ≤ M.kA (q * r) := fun g hg =>
  (mem_kA M (mul_mem_moduli hq hr) g).2
    ⟨kH_crt M hq hr h ⟨kA_le M hq hg.1, kA_le M hr hg.2⟩,
      dv_mul_of_coprime_v hq.1 hr.1 h (dv_sV M hq hg.1) (dv_sV M hr hg.2)⟩

/-- The vector of a commutator of deep elements. -/
theorem dv_sV_comm {g h : gen Ω} (hg : Dv m (sS M g - 1)) (hh : Dv k (sS M h - 1))
    (hg' : Dv m (sV M g)) (hh' : Dv k (sV M h)) : Dv (m * k) (sV M ⁅g, h⁆) := by
  rw [sV_comm]
  refine Dv.sub (Dv.mulVec ?_ hh') (mul_comm k m ▸
    (dv_hom_conj _ hh g).mulVec hg')
  have := hg.sub ((dv_hom_comm _ hg hh).of_dvd (dvd_mul_right m k))
  rwa [sub_sub_sub_cancel_right] at this

theorem kA_comm (hm : m ∈ moduli q₀) (hk : k ∈ moduli q₀) {g h : gen Ω}
    (hg : g ∈ M.kA m) (hh : h ∈ M.kA k) : ⁅g, h⁆ ∈ M.kA (m * k) := by
  obtain ⟨g1, g2⟩ := (mem_kA M hm g).1 hg
  obtain ⟨h1, h2⟩ := (mem_kA M hk h).1 hh
  exact (mem_kA M (mul_mem_moduli hm hk) _).2
    ⟨kH_comm M hm hk g1 h1, dv_sV_comm M (dv_sS M hm g1) (dv_sS M hk h1) g2 h2⟩

theorem kcomm_mul {q₀ : ℕ} {Γ : Type} [Group Γ] (K : ℕ → Subgroup Γ)
    (hanti : ∀ q ∈ moduli q₀, ∀ r, r ∣ q → K q ≤ K r)
    (hone : ∀ g, g ∈ K 1)
    (hc : ∀ m ∈ moduli q₀, ∀ k ∈ moduli q₀, ∀ g ∈ K m, ∀ h ∈ K k, ⁅g, h⁆ ∈ K (m * k)) :
    KComm (moduli q₀) K := by
  intro p j k hp hj hk hf g hg h hh
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero]; exact hone _
  have hcop : p.Coprime q₀ := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk0.ne') hf.2
  have hmem : ∀ i, p ^ i ∈ moduli q₀ := fun i => ⟨pow_pos hp.pos i, hcop.pow_left i⟩
  have := hc _ (hmem j) _ (hmem j) g hg h hh
  rw [← pow_add, ← two_mul] at this
  exact hanti _ (hmem _) _ (pow_dvd_pow p hk) this

theorem moduli_one (q₀ : ℕ) : 1 ∈ moduli q₀ := ⟨one_pos, Nat.coprime_one_left _⟩

theorem kH_kcomm : KComm (moduli q₀) M.kH :=
  kcomm_mul M.kH (fun _ h _ => kH_anti M h) (fun g => (mem_kH_dv M (moduli_one q₀) g).2
    ⟨(mem_mker_dv M.toModel (moduli_one q₀) g).2 (Dv.one _), Dv.one _⟩)
    fun _ hm _ hk _ hg _ hh => kH_comm M hm hk hg hh

theorem kA_kcomm : KComm (moduli q₀) M.kA :=
  kcomm_mul M.kA (fun _ h _ => kA_anti M h) (fun g => (mem_kA M (moduli_one q₀) g).2
    ⟨(mem_kH_dv M (moduli_one q₀) g).2
      ⟨(mem_mker_dv M.toModel (moduli_one q₀) g).2 (Dv.one _), Dv.one _⟩, Dv.one _⟩)
    fun _ hm _ hk _ hg _ hh => kA_comm M hm hk hg hh

/-- The Levi kernels form a family. -/
theorem hfam : KFam (moduli q₀) M.kH (M.𝔤.D ^ 2 + M.n ^ 2) where
  pos _ h := h.1
  dvd_mem _ h _ := mem_moduli_of_dvd h
  normal _ := kH_normal M
  fin _ := kH_fin M
  anti _ h _ := kH_anti M h
  crt _ h _ h' := kH_crt M h h'
  size _ := kH_size M
  comm p j hp hj := kH_kcomm M p j _ hp hj le_rfl

/-- The affine kernels form a family. -/
theorem afam : KFam (moduli q₀) M.kA (M.𝔤.D ^ 2 + M.n ^ 2 + M.n) where
  pos _ h := h.1
  dvd_mem _ h _ := mem_moduli_of_dvd h
  normal _ := kA_normal M
  fin _ := kA_fin M
  anti _ h _ := kA_anti M h
  crt _ h _ h' := kA_crt M h h'
  size _ := kA_size M
  comm p j hp hj := kA_kcomm M p j _ hp hj le_rfl

/-- The Levi reduction modulo `q`. -/
abbrev hquot (q : ℕ) : FQuot (gen Ω) := (hfam M).tower.quot q

theorem hquot_eq_one (hq : q ∈ moduli q₀) (g : gen Ω) : (hquot M q).π g = 1 ↔ g ∈ M.kH q := by
  rw [← MonoidHom.mem_ker, (hfam M).tower_ker hq]

theorem hquot_eq_iff (hq : q ∈ moduli q₀) (g h : gen Ω) :
    (hquot M q).π g = (hquot M q).π h ↔ g⁻¹ * h ∈ M.kH q := by
  rw [← hquot_eq_one M hq, map_mul, map_inv, inv_mul_eq_one]

/-- Membership in the kernel at `(∏ J)^n` is tested prime by prime. -/
theorem mem_prod_pow {Γ : Type} [Group Γ] {K : ℕ → Subgroup Γ} {N q₀ p₀ : ℕ}
    (hF : KFam (moduli q₀) K N) {J : Finset ℕ} (h : PSet q₀ p₀ J) (n : ℕ) (g : Γ) :
    g ∈ K (∏ p ∈ J, p ^ n) ↔ ∀ p ∈ J, g ∈ K (p ^ n) := by
  refine ⟨fun hg p hp => hF.anti _ (prod_pow_moduli h n) _ (dvd_prod_of_mem _ hp) hg, ?_⟩
  induction J using Finset.induction_on with
  | empty => exact fun _ => hF.mem_of_ppow (prod_pow_moduli h n) (by simp)
  | insert p J hp ih =>
    intro hg
    have h' := h.sub (subset_insert p J)
    rw [prod_insert hp]
    exact hF.crt _ (pow_mem_moduli (h p (mem_insert_self _ _)).1
      (h p (mem_insert_self _ _)).2.1 n) _ (prod_pow_moduli h' n)
      (coprime_prod_pow h' (h p (mem_insert_self _ _)).1 hp n n).symm
      ⟨hg p (mem_insert_self _ _), ih h' fun r hr => hg r (mem_insert_of_mem hr)⟩

end Model

end

end Expansion
