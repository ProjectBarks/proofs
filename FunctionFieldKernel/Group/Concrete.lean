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

public import FunctionFieldKernel.Group.Local
public import FunctionFieldKernel.Iface.Local
public import FunctionFieldKernel.Iface.Density

/-!
# The adelic system of a `Setup` and the local description of `Γ`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField IsDedekindDomain

noncomputable section

/-! ### Levels -/

section Lev

variable {Fc : Type} [Field Fc] [FFld Fc] {W : Set (Place Fc)}

/-- The trivial level. -/
def levOne (W : Set (Place Fc)) : Level W :=
  ⟨⊤, top_ne_bot, fun v _ h => v.isPrime.ne_top (top_le_iff.1 h)⟩

/-- The product of two levels. -/
def levMul (l m : Level W) : Level W :=
  ⟨l.1 * m.1, mul_ne_zero l.2.1 m.2.1, fun v hv h =>
    (v.isPrime.mul_le.1 h).elim (l.2.2 v hv) (m.2.2 v hv)⟩

/-- A power of a place outside `W`. -/
def levPow {v : Place Fc} (hv : v ∉ W) (n : ℕ) : Level W :=
  ⟨v.asIdeal ^ n, pow_ne_zero n v.ne_bot, fun w hw h => hv (by
    have := w.isPrime.le_of_pow_le h
    rwa [← HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top this)] at hw)⟩

open Classical in
/-- The part of an ideal outside `W`. -/
def levOut (W : Set (Place Fc)) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) : Level W :=
  ⟨part (· ∉ W) hI, part_ne_bot _ hI, fun _ hv h =>
    not_dvd_part _ hI (not_not.2 hv) (Ideal.dvd_iff_le.2 h)⟩

theorem ordI_levOut {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) {v : Place Fc} (hv : v ∉ W) :
    ordI v (levOut W hI).1 = ordI v I := by
  classical
  change ordI v (part (· ∉ W) hI) = _
  rw [ordI_part, ite_eq_left hv]

theorem ordI_levPow {v : Place Fc} (hv : v ∉ W) (n : ℕ) : ordI v (levPow hv n).1 = n := by
  change ordI v (v.asIdeal ^ n) = _
  rw [ordI_pow v v.ne_bot, ordI_self, mul_one]

end Lev

/-! ### Local description of the global groups -/

variable {Z : Setup}

theorem mem_gammaW_iff {W : Set (Place Z.k)} {g : Z.G} :
    g ∈ gammaW Z.isOrder W ↔ ∀ v, v ∉ W → Z.InK v 0 (Z.toLoc v g) := by
  have hL := isLat_of_isOrder Z.isOrder
  rw [mem_gammaW, inOS_iff hL, inOS_iff hL]
  simp only [inK_zero]
  refine ⟨fun h v hv => h.1 v hv, fun h => ⟨h, fun v hv => ?_⟩⟩
  rw [KernelCore.Algebra.qmap_star]; exact star_mem_cpl Z.isOrder (h v hv)

theorem mem_congW_iff {W : Set (Place Z.k)} {I : Ideal (OInt Z.k)} (hI : I ≠ ⊥)
    {g : gammaW Z.isOrder W} :
    g ∈ congW Z.isOrder W I ↔ ∀ v, v ∉ W → Z.InK v (expo v I) (Z.toLoc v g) := by
  change InIOS _ _ _ _ ↔ _
  rw [inIOS_iff (isLat_of_isOrder Z.isOrder) W hI]
  refine forall₂_congr fun v hv => ?_
  have h0 : (locOrd Z.isOrder v).val (Z.toLoc v g) ∈ (locOrd Z.isOrder v).O :=
    inK_zero.1 (mem_gammaW_iff.1 g.2 v hv)
  rw [← inK_iff_gen hI, LocOrd.mem_K, and_iff_right h0, in_gen_iff _ hI, map_sub, map_one]
  rfl

theorem mem_gamma_iff {g : Z.G} : g ∈ Z.Gamma ↔ ∀ v : Z.Out, Z.InK v.1 0 (Z.toLoc v.1 g) :=
  mem_gammaW_iff.trans ⟨fun h v => h v.1 v.2, fun h v hv => h ⟨v, hv⟩⟩

theorem mem_cong_iff {l : Z.Lev} {g : Z.Gamma} :
    g ∈ Z.cong l ↔ ∀ v : Z.Out, Z.InKl v.1 l (Z.toLoc v.1 g) :=
  (mem_congW_iff l.2.1).trans ⟨fun h v => h v.1 v.2, fun h v hv => h ⟨v, hv⟩⟩

theorem mem_gammaW_out {W : Set (Place Z.k)} {g : Z.G} :
    g ∈ Z.GammaW W ↔ ∀ v : Z.Out, v.1 ∉ W → Z.InK v.1 0 (Z.toLoc v.1 g) :=
  mem_gammaW_iff.trans ⟨fun h v hv => h v.1 (not_or.2 ⟨v.2, hv⟩),
    fun h v hv => h ⟨v, (not_or.1 hv).1⟩ (not_or.1 hv).2⟩

theorem mem_congW_out {W : Set (Place Z.k)} {I : Ideal (OInt Z.k)} (hI : I ≠ ⊥)
    {g : Z.GammaW W} : g ∈ congW Z.isOrder _ I ↔
      ∀ v : Z.Out, v.1 ∉ W → Z.InK v.1 (expo v.1 I) (Z.toLoc v.1 g) :=
  (mem_congW_iff hI).trans ⟨fun h v hv => h v.1 (not_or.2 ⟨v.2, hv⟩),
    fun h v hv => h ⟨v, (not_or.1 hv).1⟩ (not_or.1 hv).2⟩

/-! ### The system -/

variable (Z) in
/-- The family of local orders outside `S`. -/
def ords : OrdSys Z.Out Z.Lev Z.G (fun v => Kv v.1) (fun v => Z.Dv v.1) (fun v => Z.Gv v.1) :=
  ofIdeals (S := (Z.S : Set (Place Z.k))) (fun v => locOrd Z.isOrder v.1) (fun l : Z.Lev => l.1)
    (fun l => l.2.1) (levOne _) rfl (fun l m => ⟨levMul l m, rfl⟩)
    (fun v n => ⟨levPow v.2 n, rfl⟩) (fun v => Z.toLoc v.1)
    (fun g => (finite_not_mem_cpl (isLat_of_isOrder Z.isOrder) g.val).preimage
      Subtype.val_injective.injOn)

variable (Z) in
/-- The adelic system of `Z`. -/
def sys : Sys Z.Out Z.Lev Z.G (fun v => Z.Gv v.1) := (ords Z).sys

theorem mem_K {v : Z.Out} {l : Z.Lev} {g : Z.Gv v.1} : g ∈ (sys Z).K v l ↔ Z.InKl v.1 l g :=
  inK_iff_gen l.2.1

theorem mem_K_one {v : Z.Out} {g : Z.Gv v.1} : g ∈ (sys Z).K v (sys Z).one ↔ Z.InK v.1 0 g := by
  rw [← mem_Kloc, Kloc_zero, sys, OrdSys.sys_K_one]; rfl

theorem sys_loc (v : Z.Out) (g : Z.G) : (sys Z).loc v g = Z.toLoc v.1 g := rfl

variable (Z) in
theorem gamma_eq : Z.Gamma = (sys Z).gam (sys Z).one := by
  ext g; simp only [mem_gamma_iff, Sys.mem_gam, mem_K_one, sys_loc]

theorem mem_gam_iff {l : Z.Lev} {g : Z.Gamma} : (g : Z.G) ∈ (sys Z).gam l ↔ g ∈ Z.cong l := by
  simp only [mem_cong_iff, Sys.mem_gam, mem_K, sys_loc]

/-! ### Transport along an equality of subgroups -/

section Transport

variable {G : Type} [Group G] {A B : Subgroup G}

/-- Transport of the congruence subgroup property along an equality of subgroups. -/
theorem transport_csp {L : Type} (h : A = B) (C : L → G → Prop)
    (H' : ∀ H : Subgroup A, H.FiniteIndex → ∃ m, ∀ g : A, C m g → g ∈ H) :
    ∀ H : Subgroup B, H.FiniteIndex → ∃ m, ∀ g : B, C m g → g ∈ H := by
  subst h; exact H'

theorem transport_univ {E : Type} [Group E] (h : A = B) (ι : G → E) (P : Subgroup E → Prop)
    (H' : ∀ H : Subgroup A, H.FiniteIndex →
      ∃ U : Subgroup E, P U ∧ ∀ g : A, ι g ∈ U ↔ g ∈ H) :
    ∀ H : Subgroup B, H.FiniteIndex → ∃ U : Subgroup E, P U ∧ ∀ g : B, ι g ∈ U ↔ g ∈ H := by
  subst h; exact H'

end Transport

theorem csp_iff : (sys Z).CSP ↔ Z.CSP := by
  constructor
  · intro h H hH
    obtain ⟨l, hl⟩ := transport_csp (gamma_eq Z).symm (fun l g => g ∈ (sys Z).gam l) h H hH
    exact ⟨l, fun g hg => hl g (mem_gam_iff.2 hg)⟩
  · intro h
    refine transport_csp (gamma_eq Z) (fun l g => g ∈ (sys Z).gam l) fun H hH => ?_
    obtain ⟨l, hl⟩ := h H hH
    exact ⟨l, fun g hg => hl (mem_gam_iff.1 hg)⟩

end

end KernelCore.Group
