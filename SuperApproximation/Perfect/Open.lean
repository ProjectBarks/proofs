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

public import SuperApproximation.Perfect.Lift

/-!
# Uniform openness of the closure of a perfect group
-/

@[expose] public section

set_option linter.all false

open Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_sub deep_iff sc_sc_neg)
open Calculus.Ad
open scoped commutatorElement

namespace ModelSetup.PO

noncomputable section

section Abs
variable {p d : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] {f : G →* PMat p d}
  {V : Submodule ℚ_[p] (PMat p d)} {H : Subgroup G} {a b c l E : ℕ}

theorem Rz.restrict {x : PMat p d} (h : Rz f V ⊤ a E x) (hH : ∀ g, Dg f a g → g ∈ H) :
    Rz f V H a E x := by
  obtain ⟨x1, x2, g, -, g2, g3⟩ := h
  exact ⟨x1, x2, g, hH g g2, g2, g3⟩

/-- The element found by filling has the depth of its target. -/
theorem Stp.fill' (R : Rep f V) (hS : Stp f V H a l) (ha : 2 * l + 3 ≤ a) {t : PMat p d}
    (htV : t ∈ V) (ht : Dp a t) (n : ℕ) :
    ∃ g ∈ H, Dg f a g ∧ Dp n (t - lg f g) := by
  obtain ⟨g, g1, g2, g3⟩ := hS.fill R ha htV ht n
  have g4 := g3.mono (j := a) (by omega)
  refine ⟨g, g1, Dg.of_lg (by omega) (g2.mono (by omega)) ?_, g3.mono (by omega)⟩
  simpa using ht.sub g4

theorem Stp.approx (R : Rep f V) (hS : Stp f V H a l) (ha : 2 * l + 3 ≤ a) {t : PMat p d}
    (htV : t ∈ V) (ht : Dp a t) (n : ℕ) : ∃ g ∈ H, Dg f a g ∧ Dp n (f g - pexp t) := by
  obtain ⟨g, g1, g2, g3⟩ := hS.fill' R ha htV ht n
  have g4 : Dg f 2 g := g2.mono (by omega)
  refine ⟨g, g1, g2, ?_⟩
  rw [← g4.ex]
  exact Calculus.dp_pexp_sub (g4.dl le_rfl) (ht.mono (by omega)) g3.symm

theorem Stp.root (R : Rep f V) (hS : Stp f V H a l) (ha : 2 * l + 3 ≤ a) (hab : a ≤ b) {h : G}
    (hh : Dg f (b + 1) h) : ∃ g, Dg f b g ∧ Dg f (b + 2) ((g ^ p)⁻¹ * h) := by
  have hV : sc (-1) (lg f h) ∈ V := sc_mem _ (R.log h (hh.mono (by omega)))
  have hd : Dp b (sc (-1) (lg f h)) := (dp_sc.2 (hh.dl (by omega))).mono (by omega)
  obtain ⟨g, -, g2, g3⟩ := hS b hab _ hV hd
  have g4 : Dg f 2 g := g2.mono (by omega)
  have g5 : Dg f b g := Dg.of_lg (by omega) g4 (by
    simpa using hd.sub (g3.mono (j := b) (by omega)))
  obtain ⟨k1, k2⟩ := pow_sc' (by omega) g5 1
  refine ⟨g, g5, ?_⟩
  rw [pow_one] at k1 k2
  refine (dg_inv_mul_iff (k1.mono (by omega)) (hh.mono (by omega))).2 ?_
  have := dp_sc_of (a := 1) g3 (j := (b + 2 : ℕ)) (by omega)
  rw [Nat.cast_one] at this k2
  rwa [sc_sub, sc_sc_neg, ← k2] at this

theorem Stp.cover (R : Rep f V) (hS : Stp f V H a l) (ha : 2 * l + 3 ≤ a) {K : Subgroup G}
    {n : ℕ} (hK : ∀ g, Dg f n g → g ∈ K) {h : G} (hh : Dg f a h) : h ∈ H ⊔ K := by
  obtain ⟨g, g1, g2, g3⟩ := hS.fill' R ha (R.log h (hh.mono (by omega))) (hh.dl (by omega)) n
  have := (dg_inv_mul_iff (g2.mono (by omega)) (hh.mono (by omega))).2 g3
  simpa using mul_mem (Subgroup.mem_sup_left (T := K) g1) (Subgroup.mem_sup_right (hK _ this))

end Abs

variable {d q₀ : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
  {π : QMat d →ₗ[ℚ] QVec M.𝔤.D}

theorem lieQ_le_bS {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) :
    lieQ Γ ≤ bS (lieQ Γ) (lieQ Γ) :=
  (lieQ_le_brSpan hc).trans (Submodule.span_le.2 (by
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact mem_bS hx hy))

/-- The realized lattice fills the Lie algebra below a uniform depth. -/
theorem exists_rz (hO : OpenC) (Q : QuotLink M π) : ∃ a E c c', E + 4 ≤ a ∧ c + 1 ≤ E ∧
    c' + 1 ≤ E ∧
    (∀ (p : ℕ) [Fact p.Prime] (V : Submodule ℚ_[p] (PMat p d)) (A A' B : AddSubgroup _),
      Cl V B → (∀ x ∈ A, ∀ y ∈ A', br x y ∈ B) → Near A c (lieQ (gen Ω)) ⊥ →
      Near A' c (lieQ (gen Ω)) ⊥ → Near B c' (lieQ (gen Ω)) ⊥) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ b, a ≤ b → ∀ x ∈ sp p (lieQ (gen Ω)), Dp 0 x →
      Rz (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) ⊤ b E (pw c x) := by
  obtain ⟨l, hl⟩ := exists_lifts hO Q
  obtain ⟨w, c, hw⟩ := (radSys Q).exists_fill l
  obtain ⟨c', hc'⟩ := exists_fill_br (lieQ_le_bS Q.conn) c
  have hE : c + c' + 1 + 4 ≤ c + c' + 16 := by omega
  refine ⟨w * (c + c' + 16) + (c + c' + 16), c + c' + 1, c, c', by omega, by omega, by omega,
    hc', fun p _ hq b hb x hx h0 => ?_⟩
  have hL : Lifts π ((rzLat (rep M hq) (fun _ => rfl) _ _ hE).A 0) l := fun i => by
    obtain ⟨y, hy, e⟩ := hl _ _ hE (by omega) p hq i
    exact ⟨y, Rz.shift' (by omega) hy (Nat.le_add_left _ _), e⟩
  exact Rz.shift' (by omega) ((hw p _ hL).exact hx h0) hb

theorem inLat_lg {p κ : ℕ} [Fact p.Prime] {Γ : Subgroup (GL (Fin d) ℚ)} (hκ : 2 ≤ κ) {g : Γ}
    (hg : Dg (oRep p Γ) κ g) : InLat p (lieQ Γ) κ (lg (oRep p Γ) g) :=
  ⟨lg_mem (hg.mono hκ), deep_iff.2 (hg.dl hκ)⟩

/-- Openness and the deep tower for one model. -/
theorem exists_tower (hO : OpenC) (Q : QuotLink M π) : ∃ κ s : ℕ, 16 ≤ κ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g : gen Ω,
      Deep κ (toP p (glMat (g : GL (Fin d) ℚ)) - 1) →
      InLat p (lieQ (gen Ω)) κ (plog (toP p (glMat (g : GL (Fin d) ℚ))))) ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ (T : ℕ) (x : PMat p d),
      InLat p (lieQ (gen Ω)) κ x →
      ∃ g : gen Ω, Deep κ (toP p (glMat (g : GL (Fin d) ℚ)) - 1) ∧
        Deep T (toP p (glMat (g : GL (Fin d) ℚ)) - pexp x)) ∧
    ∀ K : ℕ → Subgroup (gen Ω), (∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ Orig q g) →
      DeepTower q₀ K κ s := by
  obtain ⟨a, E, c, c', hE, hc, hc', hbr, hrz⟩ := exists_rz hO Q
  have hst : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ →
      Stp (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) ⊤ (a + 2 * c + 16) c := fun p _ hq =>
    (stp_of_rz hc (by omega) (hrz p hq a le_rfl)).mono (by omega)
  refine ⟨a + 2 * c + 16, 2 * c' + 3, by omega, fun p _ hq g hg => ?_,
    fun p _ hq T x hx => ?_, fun K hK => ?_⟩
  · exact inLat_lg (κ := a + 2 * c + 16) (by omega) (g := g) (deep_iff.1 hg)
  · obtain ⟨g, -, g2, g3⟩ := (hst p hq).approx (rep M hq) (by omega) hx.1 (deep_iff.1 hx.2) T
    exact ⟨g, deep_iff.2 g2, deep_iff.2 g3⟩
  have hK' : ∀ p n, p.Prime → ¬ p ∣ q₀ → K (p ^ n) = kO M (p ^ n) := fun p n hp hq =>
    Subgroup.ext fun g => (hK _ (pow_mem_moduli hp hq n) g).trans
      (mem_kfam _ (oInt M) (pow_mem_moduli hp hq n) g).symm
  have hF := redFam_kfam (gen Ω).subtype (oInt M)
  refine ⟨fun p i j hp hq _ _ => ?_, fun p j hp hq hj g hg => ?_,
    fun p j hp hq hj h hh => ?_, fun p i j n hp hq hi hj h hh => ?_⟩
  · rw [hK' p _ hp hq, hK' p _ hp hq, hK' p _ hp hq, pow_add]
    exact Subgroup.commutator_le.2 fun g hg h hh =>
      hF.comm (pow_mem_moduli hp hq i) (pow_mem_moduli hp hq j) hg hh
  · rw [hK' p _ hp hq] at hg ⊢
    exact (hF _ (pow_mem_moduli hp hq _) _).2 (by
      rw [map_pow]; exact dv_pow_succ hj ((hF _ (pow_mem_moduli hp hq _) _).1 hg))
  · have := Fact.mk hp
    have hm : ∀ n g, g ∈ K (p ^ n) ↔ Dg (oRep p (gen Ω)) n g := fun n g => by
      rw [hK' p _ hp hq]; exact mem_kO hq
    obtain ⟨g, g1, g2⟩ := (hst p hq).root (rep M hq) (by omega) hj ((hm _ _).1 hh)
    exact ⟨g, (hm _ _).2 g1, (hm _ _).2 g2⟩
  · have := Fact.mk hp
    have hm : ∀ n g, g ∈ K (p ^ n) ↔ Dg (oRep p (gen Ω)) n g := fun n g => by
      rw [hK' p _ hp hq]; exact mem_kO hq
    have hn : ∀ k, (hk : a ≤ k) → Near (rz (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) (K (p ^ k)) k E
        (by omega)) c (lieQ (gen Ω)) ⊥ := fun k hk x hx h0 =>
      ⟨_, Rz.restrict (hrz p hq k hk x hx h0) fun g => (hm k g).2, by
        rw [sub_self]; exact zero_mem _⟩
    have hB := hbr p _ _ _ (rz _ _ ⁅K (p ^ i), K (p ^ j)⁆ (i + j) E (by omega)) (cl_rz _)
      (fun x hx y hy => Rz.comm (rep M hq) (by omega) (by omega)
        (fun g hg h hh => Subgroup.commutator_mem_commutator hg hh) hx hy)
      (hn i (by omega)) (hn j (by omega))
    have hS := (stp_of_rz hc' (by omega) fun x hx h0 => mem_rz.1 (hB.exact hx h0)).mono
      (b := i + j + (2 * c' + 3)) (by omega)
    exact hS.cover (rep M hq) (by omega) (fun g => (hm n g).2) ((hm _ _).1 hh)

end

end ModelSetup.PO

namespace ModelSetup

/-- Uniform openness of the closure of a perfect group in its given embedding. -/
theorem perfOpen (hO : OpenC) : Shared.PerfOpenC := fun _ _ _ _ _ Q => PO.exists_tower hO Q

end ModelSetup
