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

public import ThinPart.Shared.Exp.Lat

@[expose] public section

set_option linter.all false

/-!
# The group of automorphisms integral off one prime

`offG L c v B Q` consists of the automorphisms over `k` that are integral at all primes not
above `v` and congruent to `1` modulo depth `Q + 1` at those dividing `B`. Its closure at a
prime above `v` contains the exponentials of the multiples of a nonzero nilpotent vector.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Tor Shared.Torus
  NumberField

noncomputable section

section Grp
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

variable (L) in
/-- Automorphisms integral off `v` and deep at the primes dividing `B`. -/
def offG (c : Bracket D k) (v : Pm k) (B Q : ℕ) : Subgroup (Mat D k)ˣ :=
  autGroup c ⊓ (dpG (fun w : Pm L => und k w ≠ v) 0 ⊓
    dpG (fun w : Pm L => und k w ≠ v ∧ rc w ∣ B) (Q + 1))

variable {c : Bracket D k} {v : Pm k} {B Q : ℕ} {g : (Mat D k)ˣ}

theorem offG_le : offG L c v B Q ≤ autGroup c := inf_le_left

theorem mem_offG (hg : g ∈ autGroup c)
    (h1 : ∀ w : Pm L, und k w ≠ v → ¬ rc w ∣ B → Ig w (up L g))
    (h2 : ∀ w : Pm L, und k w ≠ v → rc w ∣ B → Cg w (Q + 1) (up L g)) : g ∈ offG L c v B Q := by
  refine ⟨hg, fun w hw => ?_, fun w hw => cgG_of_cg (by exact_mod_cast h2 w hw.1 hw.2) (by omega)⟩
  by_cases hB : rc w ∣ B
  · exact cgG_of_ig ((h2 w hw hB).ig (by omega))
  · exact cgG_of_ig (h1 w hw hB)

theorem ig_of_offG (hg : g ∈ offG L c v B Q) {w : Pm L} (hw : und k w ≠ v) : Ig w (up L g) :=
  ig_of_cgG (hg.2.1 w hw)

theorem cg_of_offG (hg : g ∈ offG L c v B Q) {w : Pm L} (hw : und k w ≠ v) (hB : rc w ∣ B) :
    Cg w (Q + 1) (up L g) := by exact_mod_cast (hg.2.2 w ⟨hw, hB⟩).1

/-- A modulus of order at least `Q` at the primes dividing `B`. -/
theorem exists_mod (hB : 0 < B) (Q : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ w : Pm L, rc w ∣ B → (Q : ℤ) ≤ ord w (N : L) :=
  ⟨B ^ Q, pow_pos hB _, fun _ h => le_ord_pow hB Q h⟩

variable [IsGalois k L] {hc : IsSemisimple c} {g₀ : Mat D k} (G : GTor hc L g₀)

/-- **Expansion off `v`.** -/
theorem exists_expand (hr : 0 < G.S.r) (hsp : Submodule.span k (qs c : Set (Mat D k)) = ⊤)
    (hseed : ∀ N : ℕ, 0 < N → ∃ b ∈ autGroup c, b ≠ 1 ∧
      ∀ w : Pm L, Ig w (up L b) ∧ Cg w (ord w (N : L)) (up L b))
    {w : Pm L} {l : Fin G.S.r → ℤ} {i : Fin G.S.m} (hl : dtr G w l i ≠ 0) (hB : 0 < B) (Q : ℕ) :
    ∃ (s : Fin G.S.r → Lˣ) (y : Vec D L), y ≠ 0 ∧ Gr G.R w s 1 y ∧ Fx (k := k) w y ∧
      ∀ (r : k) (K : ℤ), ∃ g ∈ offG L c (und k w) B Q,
        Dm w K ((up L g : Mat D L) - nilExp (algebraMap k L r • ad (c.map (algebraMap k L)) y)) ∧
        Dm w K ((((up L g)⁻¹ : (Mat D L)ˣ) : Mat D L) -
          nilExp (-(algebraMap k L r • ad (c.map (algebraMap k L)) y))) := by
  set H := offG L c (und k w) B Q
  have hoff : ∀ w', und k w' ≠ und k w → ¬ Orb k w w' := fun w' h o => h (Orb.und_eq o)
  -- the torus point
  obtain ⟨lf, hlf⟩ := exists_fb G.R
  obtain ⟨B₁, hB₁, hfb⟩ := ev_fb G.R
  obtain ⟨N, hN, hNQ⟩ := exists_mod (L := L) (Nat.mul_pos hB hB₁) (Q + 1 + 2 * lf)
  obtain ⟨s, e, hs, he, hs1, hs2⟩ := exists_su G w l hN
  set t := dn G hs
  have ht : up L t = G.R.T s := dn_eq G hs
  have hcg : ∀ w', und k w' ≠ und k w → rc w' ∣ B * B₁ → Cg w' (Q + 1) (up L t) :=
    fun w' h1 h2 => by
      rw [ht]
      refine Cg.mono ((hlf w').cg fun j => (hs2 w' (hoff w' h1) j w' rfl).2) ?_
      have := hNQ w' h2; push_cast at this; omega
  have htH : t ∈ H := mem_offG (dn_mem G hs) (fun w' h1 h2 => by
      by_cases h3 : rc w' ∣ B₁
      · exact (hcg w' h1 (h3.mul_left B)).ig (by omega)
      rw [ht]
      refine (hfb w' h3).ig (G.S.ev_inj (funext fun i => ?_))
      rw [ev_dvOf, ev_zero']
      exact (hs2 w' (hoff w' h1) i w' rfl).1) fun w' h1 h2 => hcg w' h1 (h2.mul_right B₁)
  -- the deeper group
  obtain ⟨F, M, hM, hF, hspan⟩ := exists_zspan (qs_eq_top G hr hsp)
  obtain ⟨B₂, hB₂, hF2⟩ := Ev.finset F fun f _ => ev_ig (up L f)
  obtain ⟨l₂, hl₂⟩ := exists_bdm fun p : F × Bool =>
    if p.2 then (up L (p.1 : (Mat D k)ˣ) : Mat D L)
    else (((up L (p.1 : (Mat D k)ˣ))⁻¹ : (Mat D L)ˣ) : Mat D L)
  have hB' : 0 < B * B₂ := Nat.mul_pos hB hB₂
  set H' := offG L c (und k w) (B * B₂) (Q + 2 * l₂)
  have hconj : ∀ f ∈ F, f ∈ autGroup c ∧ ∀ h ∈ H', f * h * f⁻¹ ∈ H := fun f hf =>
    ⟨hF f hf, fun h hh => by
      have f1 : ∀ w, Dm w (-l₂) (up L f : Mat D L) := fun w => by simpa using hl₂ w (⟨f, hf⟩, true)
      have f2 : ∀ w, Dm w (-l₂) (((up L f)⁻¹ : (Mat D L)ˣ) : Mat D L) := fun w => by
        simpa using hl₂ w (⟨f, hf⟩, false)
      have key : ∀ w', und k w' ≠ und k w → rc w' ∣ B * B₂ →
          Cg w' (Q + 1) (up L (f * h * f⁻¹)) := fun w' h1 h2 => by
        rw [map_mul, map_mul, map_inv]
        exact (cg_conj' (f1 w') (f2 w') (cg_of_offG hh h1 h2)).mono (by push_cast; omega)
      refine mem_offG (mul_mem (mul_mem (hF f hf) (offG_le hh)) (inv_mem (hF f hf)))
        (fun w h1 _ => ?_) fun w h1 h2 => key w h1 (h2.mul_right _)
      by_cases h3 : rc w ∣ B * B₂
      · exact (key w h1 h3).ig (by omega)
      rw [map_mul, map_mul, map_inv]
      exact ((hF2 w (fun d => h3 (d.mul_left _)) f hf).mul (ig_of_offG hh h1)).mul
        (hF2 w (fun d => h3 (d.mul_left _)) f hf).inv⟩
  obtain ⟨m₀, hm₀⟩ := exists_opn (w := w) (H := H) (H' := H') hc hM offG_le offG_le hconj hspan
  -- the seed
  have hB'' : 0 < B * B₂ * rc w := Nat.mul_pos hB' (rc_prime w).pos
  obtain ⟨N', hN', hN'Q⟩ := exists_mod (L := L) hB'' (Q + 2 * l₂ + 1 + m₀)
  obtain ⟨b, hb, hb1, hbN⟩ := hseed N' hN'
  have hbH : b ∈ H' := mem_offG hb (fun w' _ _ => (hbN w').1) fun w' _ h =>
    (hbN w').2.mono (by have := hN'Q w' (h.mul_right _); push_cast at this; omega)
  obtain ⟨m, hm⟩ := hm₀ b hbH hb1 ((hbN w).2.mono (by
    have := hN'Q w (dvd_mul_left _ _); push_cast at this; omega))
  obtain ⟨y, hy0, hy, hf⟩ := exists_pos hs (i := i) (w := w)
    (by rw [hs1]; exact mul_ne_zero he.ne' hl)
  refine ⟨s, y, hy0, hy, hf, fun r K => ?_⟩
  have hy' := hy.smul (algebraMap k L r)
  have hf' : Fx (k := k) w (algebraMap k L r • y) := fun σ hσ => by
    rw [gv_smul, AlgEquiv.commutes, hf σ hσ]
  have hclo := ex_mem_clo hm hs
    (by rintro _ ⟨h, hh, rfl⟩; exact ⟨_, conj_mem' htH hh, by rw [map_mul, map_mul, map_inv, ht]⟩)
    (by
      rintro _ ⟨h, hh, rfl⟩
      have := conj_mem' (inv_mem htH) hh
      rw [inv_inv] at this
      exact ⟨_, this, by rw [map_mul, map_mul, map_inv, ht]⟩) hy' hf'
  have hn := hy'.nil G.ss
  set U := ex (c.map (algebraMap k L)) _
  obtain ⟨l', hl', hU, hU'⟩ := exists_dm₂ w (U : Mat D L) ((U⁻¹ : (Mat D L)ˣ) : Mat D L)
  obtain ⟨K', hK'⟩ : ∃ K' : ℤ, K' = max K 0 + 1 - 3 * l' := ⟨_, rfl⟩
  have := le_max_left K 0; have := le_max_right K 0
  obtain ⟨_, ⟨g, hg, rfl⟩, e1⟩ := Apx.int (mem_clo.1 hclo) K'
  have c1 : Cg w (max K 0 + 1 - 2 * l') (U⁻¹ * up L g) := by
    have := hU'.mul' e1 (l := max K 0 + 1 - 2 * l') (by omega)
    rwa [mul_sub, Units.inv_mul] at this
  have e2 := (c1.inv (by omega)).mul' hU' (l := K) (by omega)
  rw [sub_mul, one_mul, ← Units.val_mul, show (U⁻¹ * up L g)⁻¹ * U⁻¹ = (up L g)⁻¹ by group] at e2
  rw [coe_ex hn, ad_smul] at e1
  rw [coe_ex_inv hn, ad_smul] at e2
  exact ⟨g, hg, e1.mono (by omega), e2⟩

end Grp

end

end Shared.Exp
