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

public import TernaryKernel.Quaternion.Endgame.Inv
public import TernaryKernel.Quaternion.Inputs.Defs2

/-!
# `SemiCore` from Margulis' criterion
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace QEndgame

open Full NumberField
open QSemilocal QSemilocal.Env QInputs
open Classical

noncomputable section

/-! ### Margulis' criterion for subgroups of an ambient group -/

section Abs
variable {G : Type} [Group G]

/-- A homomorphism on `A`, extended by `1`. -/
def ext1 {A : Subgroup G} {Q' : Type} [Group Q'] (ψ : A →* Q') (g : G) : Q' :=
  if h : g ∈ A then ψ ⟨g, h⟩ else 1

theorem ext1_coe {A : Subgroup G} {Q' : Type} [Group Q'] (ψ : A →* Q') (g : A) :
    ext1 ψ g = ψ g := dite_eq_left g.2

theorem crit_abs (hM : MargulisCrit) (A F N K : Subgroup G) (hFA : F ≤ A)
    (hFn : ∀ a ∈ A, ∀ f ∈ F, a * f * a⁻¹ ∈ F) (hNn : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    (hfin : N.relIndex F ≠ 0) (hK : ∀ s ∈ K, ∀ a ∈ A, a * s = s * a)
    (hsq : ∀ x ∈ A, ∃ f ∈ F, ∃ s ∈ K, s ∈ A ∧ x * x = f * s)
    (hsq' : ∀ f ∈ F, ∃ x ∈ A, ∃ s ∈ K, s ∈ A ∧ ∃ n ∈ N, n ∈ F ∧ f * n = x * x * s)
    (hχ : ∀ q : ℕ, q.Prime → ∀ φ : G → ZMod q,
      (∀ g ∈ F, ∀ h ∈ F, φ (g * h) = φ g + φ h) → (∀ n ∈ N, n ∈ F → φ n = 0) →
      ∀ g ∈ F, φ g = 0)
    (hinv : ∀ f ∈ F, ∃ g ∈ F, g * f * g⁻¹ * f ∈ N)
    (hsupp : ∀ (Q' : Type) [Group Q'] [Finite Q'] (φ : G → Q'),
      (∀ a ∈ A, ∀ b ∈ A, φ (a * b) = φ a * φ b) → (∀ a ∈ A, φ a⁻¹ = (φ a)⁻¹) →
      (∀ g ∈ F, φ g = 1) → ∀ x ∈ A, ∃ n ∈ F, n ∈ N ∧ ∃ L : Subgroup G,
        (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧ x * n ∈ L ∧ ∀ h ∈ A, ∃ l ∈ L, l ∈ A ∧ φ l = φ h) :
    F ≤ N := by
  let F' := F.subgroupOf A
  let N' := (N ⊓ F).subgroupOf A
  let K' := K.subgroupOf A
  have hF' : F'.Normal := ⟨fun f hf a => hFn a a.2 f hf⟩
  have hN' : N'.Normal := ⟨fun n hn a => ⟨hNn a a.2 n hn.1, hFn a a.2 n hn.2⟩⟩
  have hidx : N'.relIndex F' ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hFA, Subgroup.inf_relIndex_right]; exact hfin
  have := hM A F' N' K' hF' hN' (fun _ h => h.2) hidx
    (fun s hs => Subgroup.mem_center_iff.2 fun a => Subtype.ext (hK s hs a a.2))
    (fun x => by
      obtain ⟨f, hf, s, hs, hsA, e⟩ := hsq x x.2
      exact ⟨⟨f, hFA hf⟩, hf, ⟨s, hsA⟩, hs, Subtype.ext e⟩)
    (fun f hf => by
      obtain ⟨x, hx, s, hs, hsA, n, hn, hnF, e⟩ := hsq' f hf
      exact ⟨⟨x, hx⟩, ⟨s, hsA⟩, hs, ⟨n⁻¹, hFA (inv_mem hnF)⟩, ⟨N.inv_mem hn, F.inv_mem hnF⟩,
        Subtype.ext (by change (f : G) = x * x * s * n⁻¹; rw [← e, mul_inv_cancel_right])⟩)
    (fun q hq φ hφ h0 g hg => by
      let ψ : G → ZMod q := fun g => if h : g ∈ A then φ ⟨g, h⟩ else 0
      have hψ : ∀ g : A, ψ g = φ g := fun g => dite_eq_left g.2
      have := hχ q hq ψ (fun a ha b hb => by
          rw [hψ ⟨a, hFA ha⟩, hψ ⟨b, hFA hb⟩, hψ ⟨a * b, hFA (mul_mem ha hb)⟩]
          exact hφ ⟨a, hFA ha⟩ ha ⟨b, hFA hb⟩ hb)
        (fun n hn hnF => by rw [hψ ⟨n, hFA hnF⟩]; exact h0 _ ⟨hn, hnF⟩) g hg
      rwa [hψ] at this)
    (fun f hf => by
      obtain ⟨g, hg, h⟩ := hinv f hf
      exact ⟨⟨g, hFA hg⟩, hg, h, F.mul_mem (F.mul_mem (F.mul_mem hg hf) (F.inv_mem hg)) hf⟩)
    (fun C hC hCf _ _ x => by
      have : (F' ⊔ C).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
      let π := QuotientGroup.mk' (F' ⊔ C)
      obtain ⟨n, hnF, hn, L, hL, hx, hs⟩ := hsupp (A ⧸ F' ⊔ C) (ext1 π)
        (fun a ha b hb => by
          rw [ext1_coe π ⟨a, ha⟩, ext1_coe π ⟨b, hb⟩, ext1_coe π ⟨a * b, mul_mem ha hb⟩]
          exact map_mul π ⟨a, ha⟩ ⟨b, hb⟩)
        (fun a ha => by
          rw [ext1_coe π ⟨a, ha⟩, ext1_coe π ⟨a⁻¹, inv_mem ha⟩]
          exact map_inv π ⟨a, ha⟩)
        (fun g hg => by
          rw [ext1_coe π ⟨g, hFA hg⟩]
          exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left hg)) x x.2
      refine ⟨L.subgroupOf A, fun a ha b hb => Subtype.ext (hL a ha b hb),
        ⟨⟨n, hFA hnF⟩, ⟨hn, hnF⟩, hx⟩, fun h => ?_⟩
      obtain ⟨l, hl, hlA, e⟩ := hs h h.2
      rw [ext1_coe π ⟨l, hlA⟩, ext1_coe π h] at e
      obtain ⟨f, hf, c, hc, e'⟩ := Subgroup.mem_sup_of_normal_right.1 (QuotientGroup.eq.1 e)
      exact ⟨⟨l, hlA⟩, hl, f, hf, c, hc, by rw [mul_assoc, e', mul_inv_cancel_left]⟩)
  exact fun f hf => (this (show (⟨f, hFA hf⟩ : A) ∈ F' from hf)).1

end Abs

/-! ### The application -/

variable {k : Type} [Field k] [NumberField k] {E : Env k} {N : Subgroup E.U} {r : ℕ}

theorem Hyp.le_of_crit (hM : MargulisCrit) (hN : Hyp E N r)
    (hχ : ∀ q : ℕ, q.Prime → ∀ φ : E.U → ZMod q,
      (∀ g ∈ E.F r, ∀ h ∈ E.F r, φ (g * h) = φ g + φ h) →
      (∀ n ∈ N, n ∈ E.F r → φ n = 0) → ∀ g ∈ E.F r, φ g = 0) : E.F r ≤ N := by
  have hcen : ∀ w : E.U, scU w ∈ Subgroup.center E.U := fun w =>
    Subgroup.mem_center_iff.2 fun u => (scU_comm w u).symm
  refine crit_abs hM (E.H r) (E.F r) N (Subgroup.center E.U) inf_le_left
    (fun a ha f hf => conj_mem_F (H_anti (Nat.zero_le r) ha) hf)
    (fun a ha n hn => hN.conj_mem ha hn)
    (fun h => hN.fin (Subgroup.relIndex_eq_zero_of_le_right (inf_le_right : E.F r ≤ E.S) h))
    (fun s hs a _ => Subgroup.mem_center_iff.1 hs a)
    (fun x hx => ⟨_, sqU_mem_F hx, _, hcen x, scU_mem_H hx, sq_eq_sqU x⟩)
    (fun f hf => ?_) hχ (fun f hf => hN.exists_inv hf) ?_
  · obtain ⟨x, hx, w, hw, e⟩ := hN.exists_sqU hf
    exact ⟨x, hx, _, inv_mem (hcen x), inv_mem (scU_mem_H hx), w, hw,
      (Subgroup.mul_mem_cancel_left _ hf).1 (e ▸ sqU_mem_F hx), by
      rw [e, sq_eq_sqU, mul_inv_cancel_right]⟩
  · intro Q' _ _ φ hφ hφi hφ1 x _
    obtain ⟨n, hn, hn', h⟩ := exists_supp hN.pos φ hφ hφi hφ1 x
    refine ⟨n, hn, hN.pw_le hn', _, fun a ha b hb => tor_comm ha hb, self_mem_tor _,
      fun g hg => ?_⟩
    obtain ⟨l, hl, e⟩ := h g hg
    exact ⟨l, hl.1, hl.2, e⟩

end

end QEndgame

/-- **The semilocal core**, from Margulis' criterion. -/
theorem QEndgameCore.core : QInputs.MargulisCrit → QInputs.SemiCore :=
  fun hM _ _ _ _ _ _ _ hle hnorm hfin hdense hχ =>
    QEndgame.Hyp.le_of_crit hM ⟨hle, hnorm, hfin, hdense⟩ hχ
