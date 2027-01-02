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

public import SuperApproximation.Bounded.ModelKernels
public import SuperApproximation.Affine.NonConcentration

/-!
# The congruence kernels of the affine model
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation
open Expansion (sint SMat RMat smod sqm sqm_inj liftMat sA)
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

section Generic
variable {q₀ D q r : ℕ} {Γ : Type} [Group Γ]

/-- `K` is the family of kernels of reduction of `φ`. -/
def RedFam (φ : Γ →* SMat q₀ D) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ Expansion.Dv q (φ g - 1)

/-- Reduction of `φ` modulo `q`. -/
def redOf (φ : Γ →* SMat q₀ D) (hq : q.Coprime q₀) : Γ →* RMat q D :=
  (smod hq).toMonoidHom.comp φ

theorem dv_sub_one_iff (φ : Γ →* SMat q₀ D) (hq : q ∈ moduli q₀) (g : Γ) :
    Expansion.Dv q (φ g - 1) ↔ redOf φ hq.2 g = 1 := by
  rw [← Expansion.smod_eq_iff hq, map_one]; rfl

theorem comm_sub_one (φ : Γ →* SMat q₀ D) (g h : Γ) : φ ⁅g, h⁆ - 1 =
    ((φ g - 1) * (φ h - 1) - (φ h - 1) * (φ g - 1)) * (φ g⁻¹ * φ h⁻¹) := by
  have hi : ∀ g, φ g * φ g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have e : φ g * φ h * (φ g⁻¹ * φ h⁻¹) = φ ⁅g, h⁆ := by
    simp only [commutatorElement_def, map_mul, mul_assoc]
  have e' : φ h * φ g * (φ g⁻¹ * φ h⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (φ g), hi, one_mul, hi]
  have e'' : (φ g - 1) * (φ h - 1) - (φ h - 1) * (φ g - 1) = φ g * φ h - φ h * φ g := by
    noncomm_ring
  rw [e'', sub_mul, e, e']

theorem dv_comm_sub_one (φ : Γ →* SMat q₀ D) {m n : ℕ} {g h : Γ}
    (hg : Expansion.Dv m (φ g - 1)) (hh : Expansion.Dv n (φ h - 1)) :
    Expansion.Dv (m * n) (φ ⁅g, h⁆ - 1) := by
  rw [comm_sub_one]
  exact ((hg.mul hh).sub (mul_comm n m ▸ hh.mul hg)).mul_right _

/-- `KComm` from the doubling property. -/
theorem kcomm_of_mul {K : ℕ → Subgroup Γ} (hone : ∀ g, g ∈ K 1)
    (hanti : ∀ q ∈ moduli q₀, ∀ r, r ∣ q → K q ≤ K r)
    (hcomm : ∀ m ∈ moduli q₀, ∀ n ∈ moduli q₀, ∀ g ∈ K m, ∀ h ∈ K n, ⁅g, h⁆ ∈ K (m * n)) :
    KComm (moduli q₀) K := by
  intro p j k hp hj hk hf g hg h hh
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero]; exact hone _
  have hcop : p.Coprime q₀ := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk0.ne') hf.2
  have hmem : ∀ i, p ^ i ∈ moduli q₀ := fun i => ⟨pow_pos hp.pos i, hcop.pow_left i⟩
  have := hcomm _ (hmem j) _ (hmem j) g hg h hh
  rw [← pow_add, ← two_mul] at this
  exact hanti _ (hmem _) _ (pow_dvd_pow p hk) this

namespace RedFam
variable {φ : Γ →* SMat q₀ D} {K : ℕ → Subgroup Γ} (hK : RedFam φ K)
include hK

theorem eq_ker (hq : q ∈ moduli q₀) : K q = (redOf φ hq.2).toHomUnits.ker := by
  ext g; rw [hK q hq, dv_sub_one_iff φ hq, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem anti (hq : q ∈ moduli q₀) (hr : r ∣ q) : K q ≤ K r := fun g hg =>
  (hK r (mem_moduli_of_dvd hq hr) g).2 ((hK q hq g).1 hg |>.of_dvd hr)

theorem comm (hm : q ∈ moduli q₀) (hn : r ∈ moduli q₀) {g h : Γ} (hg : g ∈ K q)
    (hh : h ∈ K r) : ⁅g, h⁆ ∈ K (q * r) :=
  (hK _ (mul_mem_moduli hm hn) _).2 (dv_comm_sub_one φ ((hK q hm g).1 hg) ((hK r hn h).1 hh))

theorem kcomm : KComm (moduli q₀) K :=
  kcomm_of_mul (fun g => (hK 1 ⟨one_pos, Nat.coprime_one_left _⟩ g).2 (Expansion.Dv.one _))
    (fun _ h _ => hK.anti h) fun _ h _ h' _ hg _ hh => hK.comm h h' hg hh

theorem fam : KFam (moduli q₀) K (D ^ 2) where
  pos _ h := h.1
  dvd_mem _ h _ := mem_moduli_of_dvd h
  normal _ h := by rw [hK.eq_ker h]; infer_instance
  fin _ h := by
    have : NeZero _ := ⟨h.1.ne'⟩
    rw [hK.eq_ker h]; infer_instance
  anti _ h _ := hK.anti h
  crt _ hq _ hr h g hg :=
    (hK _ (mul_mem_moduli hq hr) g).2 (Expansion.dv_smat_iff.2 fun i j =>
      Expansion.dv_mul_of_coprime hq.1 hr.1 h (Expansion.dv_smat_iff.1 ((hK _ hq g).1 hg.1) i j)
        (Expansion.dv_smat_iff.1 ((hK _ hr g).1 hg.2) i j))
  size q h := by
    have : NeZero q := ⟨h.1.ne'⟩
    rw [hK.eq_ker h, Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective (fun x : (redOf φ h.2).toHomUnits.range =>
      ((x : (RMat q D)ˣ) : RMat q D)) fun x y h => Subtype.ext (Units.ext h)).trans ?_
    change Nat.card (Fin D → Fin D → ZMod q) ≤ _
    simp [← pow_mul, sq]
  comm p j hp hj := hK.kcomm p j _ hp hj le_rfl

end RedFam

section Inf
variable {K K' K'' : ℕ → Subgroup Γ} {a b : ℕ}

theorem KComm.inf (h : KComm (moduli q₀) K) (h' : KComm (moduli q₀) K')
    (e : ∀ q ∈ moduli q₀, K'' q = K q ⊓ K' q) (hone : ∀ g, g ∈ K'' 1) :
    KComm (moduli q₀) K'' := by
  intro p j k hp hj hk hf g hg g' hg'
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero]; exact hone _
  have hcop : p.Coprime q₀ := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk0.ne') hf.2
  have hmem : p ^ j ∈ moduli q₀ := ⟨pow_pos hp.pos j, hcop.pow_left j⟩
  rw [e _ hmem] at hg hg'
  rw [e _ hf]
  exact ⟨h p j k hp hj hk hf g hg.1 g' hg'.1, h' p j k hp hj hk hf g hg.2 g' hg'.2⟩

/-- The intersection of two families. -/
theorem KFam.inf (h : KFam (moduli q₀) K a) (h' : KFam (moduli q₀) K' b)
    (e : ∀ q ∈ moduli q₀, K'' q = K q ⊓ K' q) (hc : KComm (moduli q₀) K'') :
    KFam (moduli q₀) K'' (a + b) where
  pos := h.pos
  dvd_mem := h.dvd_mem
  normal q hq := by
    rw [e q hq]; have := h.normal q hq; have := h'.normal q hq; infer_instance
  fin q hq := by rw [e q hq]; have := h.fin q hq; have := h'.fin q hq; infer_instance
  anti q hq r hr := by
    rw [e q hq, e r (h.dvd_mem q hq r hr)]
    exact inf_le_inf (h.anti q hq r hr) (h'.anti q hq r hr)
  crt q hq r hr hc := by
    rw [e q hq, e r hr, e _ (mul_mem_moduli hq hr)]
    exact fun g hg => ⟨h.crt q hq r hr hc ⟨hg.1.1, hg.2.1⟩, h'.crt q hq r hr hc ⟨hg.1.2, hg.2.2⟩⟩
  size q hq := by
    rw [e q hq, pow_add]
    exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (h.size q hq) (h'.size q hq))
  comm p j hp hj := hc p j _ hp hj le_rfl

end Inf

/-- A representation over `ℤ[1/q₀]` as a homomorphism to matrices. -/
def sRep (ρ : Γ →* GL (Fin D) ℚ) (h : ∀ g, InGL q₀ (ρ g)) : Γ →* SMat q₀ D where
  toFun g := liftMat (glMat (ρ g)) fun i j => (h g i j).1
  map_one' := sqm_inj ((congrArg glMat (map_one ρ)).trans (map_one (sqm q₀ D)).symm)
  map_mul' g g' := sqm_inj (by
    rw [map_mul (sqm q₀ D)]; exact congrArg glMat (map_mul ρ g g'))

theorem one_mem_moduli : 1 ∈ moduli q₀ := ⟨one_pos, Nat.coprime_one_left _⟩

theorem dvdS_one {x : ℚ} (hx : InSInt q₀ x) : DvdS q₀ 1 x := ⟨x, hx, by simp⟩

end Generic

namespace AffModel
variable {q₀ d q : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- `σ` over `ℤ[1/q₀]`. -/
def sS : gen Ω →* SMat q₀ M.n := sRep M.σ M.σ_int

theorem tau_int (g : gen Ω) : InGL q₀ (M.τ g) := by
  have : ∀ g i j, glMat (M.τ g) i j ∈ sint q₀ := fun g i j => by
    rw [M.τ_eq]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    exacts [(sint q₀).one_mem, (sint q₀).zero_mem, M.v_int g i, (M.σ_int g i j).1]
  exact fun i j => ⟨this g i j, by rw [← map_inv]; exact this g⁻¹ i j⟩

/-- `τ` over `ℤ[1/q₀]`. -/
def sT : gen Ω →* SMat q₀ (M.n + 1) := sRep M.τ M.tau_int

open Classical in
/-- The kernels of reduction of a representation. -/
def rker {D : ℕ} (φ : gen Ω →* SMat q₀ D) (q : ℕ) : Subgroup (gen Ω) :=
  if h : q.Coprime q₀ then (redOf φ h).toHomUnits.ker else ⊤

theorem redFam_rker {D : ℕ} (φ : gen Ω →* SMat q₀ D) : RedFam φ (rker φ) := fun q hq g => by
  rw [rker, dite_eq_left hq.2, dv_sub_one_iff φ hq, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem dv_sT_iff (g : gen Ω) :
    Expansion.Dv q (M.sT g - 1) ↔ Expansion.Dv q (M.sS g - 1) ∧ DvdV q₀ q (M.v g) := by
  have e : ∀ i j, Expansion.Dv q ((M.sT g - 1) i j) ↔
      DvdS q₀ q ((affMat (M.S g) (M.v g) - 1 : QMat (M.n + 1)) i j) := fun i j => by
    rw [Expansion.dv_iff_dvdS, ← M.τ_eq]
    change DvdS q₀ q (sqm q₀ _ (M.sT g - 1) i j) ↔ _
    rw [map_sub, map_one]; rfl
  have e' : ∀ i j, Expansion.Dv q ((M.sS g - 1) i j) ↔ DvdS q₀ q ((M.S g - 1 : QMat M.n) i j) :=
    fun i j => by
    rw [Expansion.dv_iff_dvdS]
    change DvdS q₀ q (sqm q₀ _ (M.sS g - 1) i j) ↔ _
    rw [map_sub, map_one]; rfl
  have z : DvdS q₀ q 0 := ⟨0, (sint q₀).zero_mem, by simp⟩
  rw [Expansion.dv_smat_iff, Expansion.dv_smat_iff]
  simp only [e, e']
  have o : ∀ i j : Fin M.n, (affMat (M.S g) (M.v g) - 1 : QMat (M.n + 1)) i.succ j.succ =
      (M.S g - 1 : QMat M.n) i j := fun i j => by
    change M.S g i j - (1 : QMat (M.n + 1)) i.succ j.succ = _
    simp [Matrix.one_apply]
  have o1 : ∀ i : Fin M.n, (affMat (M.S g) (M.v g) - 1 : QMat (M.n + 1)) i.succ 0 = M.v g i :=
    fun i => by
    change M.v g i - (1 : QMat (M.n + 1)) i.succ 0 = _
    simp
  have o0 : ∀ j, (affMat (M.S g) (M.v g) - 1 : QMat (M.n + 1)) 0 j = 0 := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · change (1 : ℚ) - (1 : QMat (M.n + 1)) 0 0 = 0; simp
    · change (0 : ℚ) - (1 : QMat (M.n + 1)) 0 j.succ = 0; simp [(Fin.succ_ne_zero j).symm]
  simp only [Fin.forall_fin_succ, o, o1, o0, z, implies_true, true_and]
  exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩, fun h i => ⟨h.2 i, h.1 i⟩⟩

variable {M}

theorem kH_eq (hq : q ∈ moduli q₀) : M.kH q = M.ker q ⊓ rker M.sS q := by
  ext g
  rw [M.mem_kH q hq, Subgroup.mem_inf, redFam_rker _ q hq, dv_sub_one_iff _ hq]; rfl

theorem kA_eq (hq : q ∈ moduli q₀) : M.kA q = M.kH q ⊓ rker M.sT q := by
  ext g
  rw [M.mem_kA q hq, Subgroup.mem_inf, redFam_rker _ q hq, dv_sT_iff]
  refine ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have := h.1; rw [kH_eq hq] at this
  exact (redFam_rker _ q hq g).1 this.2

theorem kH_le_ker (hq : q ∈ moduli q₀) : M.kH q ≤ M.ker q := fun g hg => ((M.mem_kH q hq g).1 hg).1
theorem kA_le_kH (hq : q ∈ moduli q₀) : M.kA q ≤ M.kH q := fun g hg => ((M.mem_kA q hq g).1 hg).1

theorem mem_kH_one (g : gen Ω) : g ∈ M.kH 1 := by
  rw [kH_eq one_mem_moduli]
  exact ⟨(Expansion.mem_mker_dv _ one_mem_moduli g).2 (Expansion.Dv.one _),
    (redFam_rker _ 1 one_mem_moduli g).2 (Expansion.Dv.one _)⟩

theorem mem_kA_one (g : gen Ω) : g ∈ M.kA 1 :=
  (M.mem_kA 1 one_mem_moduli g).2 ⟨mem_kH_one g, fun i => dvdS_one (M.v_int g i)⟩

variable (M)

theorem kH_comm : KComm (moduli q₀) M.kH :=
  KComm.inf (Expansion.mker_kcomm _) (redFam_rker M.sS).kcomm (fun _ => kH_eq) mem_kH_one

theorem kA_comm : KComm (moduli q₀) M.kA :=
  KComm.inf M.kH_comm (redFam_rker M.sT).kcomm (fun _ => kA_eq) mem_kA_one

theorem famH : KFam (moduli q₀) M.kH (M.𝔤.D ^ 2 + M.n ^ 2) :=
  (Expansion.mfam _).inf (redFam_rker M.sS).fam (fun _ => kH_eq) M.kH_comm

theorem famA : KFam (moduli q₀) M.kA (M.𝔤.D ^ 2 + M.n ^ 2 + (M.n + 1) ^ 2) :=
  M.famH.inf (redFam_rker M.sT).fam (fun _ => kA_eq) M.kA_comm

end AffModel

end

end Shared
