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

public import TernaryKernel.Unitary.Core
public import TernaryKernel.Unitary.Iso
public import TernaryKernel.Unitary.Loc
public import TernaryKernel.Central.Spec

/-! # Local splitting of tame covers of unramified `SU₃` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

noncomputable section

open TernaryKernel CoreLib.NC U3
open CoreLib (Setup QA cjQ gram SUq mat InH)
open OrbitLib (nq sc)

namespace U3

variable {Z : Setup} {v : Place} [Inr v Z.δ]

theorem exists_bas (hv : Z.GoodPl v) : ∃ B : Bas (QA (Kv v) Z.δ),
    B.b = Z.b₁ ∧ B.c = Z.b₂ ∧ ord B.s = 0 ∧ ord B.b = 0 := by
  obtain ⟨h2, hδ, h1, h3⟩ := OrbitLib.good_facts hv
  have h13 : ¬ v.prime ∣ Z.b₁ * Z.b₂ := fun h =>
    ((OrbitLib.prime_prime v).dvd_mul.1 h).elim h1 h3
  obtain ⟨s, t, -, -, hst⟩ := OrbitLib.exists_split_int h2 hδ h13
  have u1 : OrbitLib.U0 (Z.b₁ : Kv v) := OrbitLib.u0_nat h1
  have u3 : OrbitLib.U0 (Z.b₂ : Kv v) := OrbitLib.u0_nat h3
  have n1 := u1.ne; have n3 := u3.ne
  let x : QA (Kv v) Z.δ := ⟨s / Z.b₂, t / Z.b₂⟩
  have hx : nq x = -(Z.b₁ : Kv v) / Z.b₂ := by
    simp only [nq, x]; push_cast at hst; field_simp; linear_combination hst
  have hxu : OrbitLib.U0 (nq x) := hx ▸ u1.neg.div u3
  refine ⟨⟨Z.b₁, Z.b₂, x, Nat.cast_ne_zero.2 Z.pos.2.1.ne', map_natCast _ _, ?_⟩, rfl, rfl, ?_, ?_⟩
  · change (Z.b₂ : QA (Kv v) Z.δ) * (x * cjQ x) = -Z.b₁
    rw [OrbitLib.mul_cj, hx, ← OrbitLib.sc_natCast, ← OrbitLib.sc_natCast, OrbitLib.sc_mul_sc,
      mul_div_cancel₀ _ n3]
    ext <;> simp
  · exact oq_of_nq (by rw [od_unit hxu]; rfl)
  · change oq (Z.b₁ : QA (Kv v) Z.δ) = 0
    rw [← OrbitLib.sc_natCast, oq_sc n1, od_unit u1]

theorem gram_eq {B : Bas (QA (Kv v) Z.δ)} (hb : B.b = Z.b₁) (hc : B.c = Z.b₂) :
    (gram Z.b₁ Z.b₂ : Mt (QA (Kv v) Z.δ)) = Dm B.b B.c := by
  rw [hb, hc]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [gram, Dm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem split_loc (hv : Z.GoodPl v) {q : ℕ} [NeZero q] (hq : ¬ v.prime ∣ q)
    {A E : Type} [Group A] [Group E] (C : Cov A E q) (j : Z.Gv v →* A)
    (hj : Function.Injective j) (σ τ : Subgroup E) (hσ : C.Inj σ) (hτ : C.Inj τ)
    (hK : ∀ g, Z.InK v 0 g → ∃ e ∈ σ, C.θ e = j g)
    (hH : ∀ g, InH (Z.lval g) → ∃ e ∈ τ, C.θ e = j g) :
    ∃ s : Z.Gv v →* E, (∀ g, C.θ (s g) = j g) ∧ ∀ g, Z.InK v 0 g → s g ∈ σ := by
  obtain ⟨B, hb, hc, hs, hb'⟩ := exists_bas hv
  let e : Gm (QA (Kv v) Z.δ) ≃* Z.Gv v :=
    (B.iso (gram_eq hb hc)).trans (MulEquiv.subgroupCongr (Z.GvS_eq hv.1).symm)
  have he : ∀ g, mat (e g) = B.Q * mv g * B.Qi := fun g => rfl
  have hKe : ∀ g, Z.InK v 0 (e g) ↔ MI (mv g) := fun g => by
    rw [← B.mi_iff hs hb', ← he]
    change e g ∈ OrbitLib.Ksub v Z 0 ↔ _
    rw [OrbitLib.mem_Ksub0]
    exact forall₂_congr fun i j => dp_qdp.symm
  let X : Ctx (QA (Kv v) Z.δ) A E q :=
    { C := C, j := j.comp e.toMonoidHom, hj := hj.comp e.injective, σ := σ, τ := τ,
      hσ := hσ, hτ := hτ,
      covK := fun g hg => hK _ ((hKe g).2 hg),
      covX := fun f => hH _ (B.fix_col (g := uM (Un.cen f)) (by simp [uM]) rfl rfl),
      covW := hH _ (B.fix_col (g := wM) rfl rfl rfl),
      ordn := by
        have h2q : ¬ v.prime ∣ 2 * q := fun h => ((OrbitLib.prime_prime v).dvd_mul.1 h).elim
          (fun h => Inr.two (δ := Z.δ) ((Nat.prime_dvd_prime_iff_eq (OrbitLib.prime_prime v) Nat.prime_two).1 h)) hq
        change oq ((2 * q : ℕ) : QA (Kv v) Z.δ) = 0
        have hu : OrbitLib.U0 ((2 * q : ℕ) : Kv v) := OrbitLib.u0_nat h2q
        rw [← OrbitLib.sc_natCast, oq_sc hu.ne, od_unit hu] }
  obtain ⟨s, hs1, hs2⟩ := X.split
  refine ⟨s.comp e.symm.toMonoidHom, fun g => ?_, fun g hg => hs2 _ ((hKe _).1 ?_)⟩
  · have := hs1 (e.symm g)
    change C.θ (s (e.symm g)) = j (e (e.symm g)) at this
    rwa [MulEquiv.apply_symm_apply] at this
  · simpa using hg

end U3

/-- Local splitting of tame covers of unramified `SU₃`. -/
theorem su3Split : SU3Split := by
  intro Z q hq
  refine ⟨{OrbitLib.placeOf q hq}, fun v hv hg hs A E _ _ C j hj σ τ hσ hτ hK hH => ?_⟩
  obtain ⟨h2, hδ, -, -⟩ := OrbitLib.good_facts hg
  have : Inr v Z.δ := ⟨h2, hδ, hs⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  refine split_loc hg (fun h => hv ?_) C j hj σ τ hσ hτ hK hH
  have := (Nat.prime_dvd_prime_iff_eq (OrbitLib.prime_prime v) hq).1 h
  rw [Finset.mem_singleton]
  exact OrbitLib.prime_injective (by rw [OrbitLib.prime_placeOf, this])

end

end ShellLib
