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

public import ThinPart.Shared.Asm.Main
public import ThinPart.LieArith.CvRat

@[expose] public section

set_option linter.all false

/-! # The abstract cover from the rational points of the canonical cover -/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Asm

open Matrix Finset Real NumberField ThinPart
open LevelTheory (logN)
open LevelTheory.Sh (dl ShellC)
open LieArith (RSys)
open LieArith.Cv (Mdl Cst0 Abs1 Det ratE CtlE zk expo)
open WeightModel.HW (nn bk Sm Vld exists_boundS)

noncomputable section

theorem log_le_of_le {a b : ℕ} (ha : a ≠ 0) (h : a ≤ b) : log a ≤ log b :=
  log_le_log (by positivity) (by exact_mod_cast h)

/-- The index bound for elements defined over `E`. -/
theorem exists_idxE (N R₀ d : ℕ) : ∃ (e : ℕ) (c : ℝ), 0 < e ∧ 0 ≤ c ∧
    ∀ (A : Amb) (P : Arith A) (L F : Type) [Field L] [NumberField L] [Algebra P.k L] [Field F]
      (f : L →+* F) (n R : ℕ) (blk : Fin n → Fin R) (b : 𝓞 P.k) (Y : Type) [Group Y]
      (ρ : Y →* (Mat n F)ˣ), n ≤ N → R ≤ R₀ → Module.finrank P.k L ≤ d → b ≠ 0 →
      (∀ y, CtlE f blk (algebraMap (𝓞 P.k) (𝓞 L) b) (ρ y)) →
      (ratE f ρ).index ≠ 0 ∧ log (ratE f ρ).index ≤ c * bud L b ∧
        ∀ y : Y, y ^ e ∈ ratE f ρ :=
  let ⟨e, c, he, hc, H⟩ := exists_idx_bound N R₀ d
  ⟨e, c, he, hc, fun A P L F _ _ _ _ f => @H A P L F _ _ _ _ f.toAlgebra⟩

/-- The local hypotheses for absorption in characteristic `p`. -/
def LocK {S : RSys} {D : ℕ} {h : S.r + S.m = D} (hv : Vld h) (K : Type) [Field K] (p : ℕ) : Prop :=
  D ≤ p ∧ ¬ p ∣ LieArith.Cv.den h ∧ (∃ e, LieArith.Cv.Ker hv (AlgebraicClosure K) e) ∧
    Abs1 hv K ∧ Det hv (AlgebraicClosure K)

theorem exists_locK (D : ℕ) : ∃ p₀ : ℕ, ∀ (S : RSys) (h : S.r + S.m = D) (hv : Vld h), Sm S →
    ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p], p₀ < p → LocK hv K p := by
  obtain ⟨e, p₀, -, hD, H⟩ := LieArith.Cv.exists_absK D
  obtain ⟨p₁, H₁⟩ := LieArith.Cv.exists_abs1 D
  refine ⟨max p₀ p₁, fun S h hv hs K _ _ p _ _ hp => ?_⟩
  obtain ⟨-, a, b⟩ := H S h hv hs K p (lt_of_le_of_lt (le_max_left _ _) hp)
  exact ⟨hD.trans ((le_max_left _ _).trans hp.le), b, ⟨e, a⟩,
    H₁ S h hv hs K p (lt_of_le_of_lt (le_max_right _ _) hp)⟩

/-- Uniform constants in the dimension. -/
theorem exists_cstA (D : ℕ) : ∃ (e₀ c₀ p₀ : ℕ), 0 < e₀ ∧
    ∀ (S : RSys), S.r + S.m ≤ D → Sm S → expo S ∣ e₀ ∧ zk S ^ S.r ≤ c₀ ∧
      ∀ (D' : ℕ) (h' : S.r + S.m = D') (hv : Vld h') (K : Type) [Field K] [Finite K] (p : ℕ)
        [Fact p.Prime] [CharP K p], p₀ < p → LocK hv K p := by
  obtain ⟨N, hN⟩ := exists_boundS D expo
  obtain ⟨c₀, hc⟩ := exists_boundS D fun S => zk S ^ S.r
  obtain ⟨p₀, H⟩ := GapTheory.Flt.exists_ge (range (D + 1))
    (Q := fun D' p₀ => ∀ (S : RSys) (h : S.r + S.m = D') (hv : Vld h), Sm S →
      ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p], p₀ < p → LocK hv K p)
    (fun _ _ _ hle H S h hv hs K _ _ p _ _ hp => H S h hv hs K p (hle.trans_lt hp))
    fun D' _ => exists_locK D'
  exact ⟨N.factorial, c₀, p₀, N.factorial_pos, fun S h hs =>
    ⟨Nat.dvd_factorial (LieArith.Cv.expo_pos S) (hN S h hs), hc S h hs, fun D' h' hv K _ _ p _ _ hp =>
      H D' (mem_range.2 (by omega)) S h' hv hs K p hp⟩⟩

section
variable {A : Amb} {P : Arith A} {r : Rat P} {L : Type} [Field L] [NumberField L] [Algebra P.k L]
  [IsGalois P.k L]

/-- **The kit of a model.** -/
def kitOf (W : Mdl r L) (hC : W.HasCtl) {e₀ f c₀ p₀ : ℕ} {E E₁ E₂ E₃ : ℝ}
    (he : expo W.S ∣ e₀) (hc : zk W.S ^ W.S.r ≤ c₀)
    (hK : ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p], p₀ < p → LocK W.hv K p)
    (hY : W.YL.index ≠ 0 ∧ log W.YL.index ≤ E₁ ∧ ∀ y : W.Y, y ^ f ∈ W.YL)
    (h₂ : log (c₀ ^ Module.finrank P.k L : ℕ) ≤ E₂) (h₃ : log W.S.m.factorial ≤ E₃)
    (hE : E₁ + E₂ + E₃ ≤ E) (hb : logN W.b ≤ E) (h0 : 0 ≤ E) :
    Kit r L (nn W.S) W.S.r (e₀ * f * e₀) p₀ E :=
  have hidx : (W.rep.comp W.XR.subtype).range.relIndex (dl r) ≠ 0 ∧
      log ((W.rep.comp W.XR.subtype).range.relIndex (dl r)) ≤ E₁ + E₂ + E₃ := by
    obtain ⟨g1, g2⟩ := W.idx_gal hc
    obtain ⟨i1, i2⟩ := relIndex_trans (inf_le_left : W.XR ≤ W.YL) le_top (B := E₁) g1 ((log_le_of_le g1 g2).trans h₂)
      (by rw [Subgroup.relIndex_top_right]; exact hY.1) (by rw [Subgroup.relIndex_top_right]; exact hY.2.1)
    rw [Subgroup.relIndex_top_right] at i1 i2
    rw [MonoidHom.range_comp, Subgroup.range_subtype, add_comm E₁]
    exact relIndex_map_trans W.rep (by rintro _ ⟨y, rfl⟩; exact W.mem y) i1 i2 W.idx.1
      ((log_le_of_le W.idx.1 W.idx.2).trans h₃)
  { C := W.toCov hC _ fun g hg => W.lift_XR he hY.2.2 ((dvd_mul_left _ _).trans he) hg
    e0_dvd := dvd_rfl
    b_le := hb
    X0 := ⊤
    pow0 := fun _ => trivial
    idx_ne := by rw [← MonoidHom.range_eq_map]; exact hidx.1
    idx_le := by rw [← MonoidHom.range_eq_map]; exact hidx.2.trans hE
    m := 1
    m_ne := one_ne_zero
    m_le := by simpa [logN] using h0
    absorb := fun v hp hb _ hd hdm Z N hN hZ x _ => by
      obtain ⟨hD, hden, ⟨e, hK⟩, hA, hdet⟩ := hK (LieArith.Cv.Rv v) (chr v) hp
      have hoff : ∀ w : Tor.Pm L, Exp.und P.k w = v → GapTheory.Flt.Off W.b w := fun w hw => by
        rw [GapTheory.Flt.Off, hw]; exact hb
      have T : LieArith.Cv.At W.hv (GapTheory.Lat.isLattice_lieLat r) P.ck W.B
          (W.rep.comp W.XR.subtype) W.uL v :=
        ⟨⟨P.simple.2.1, (GapTheory.Lat.isLattice_lieLat r).1, (GapTheory.Lat.isLattice_lieLat r).2,
          fun _ hy _ hz => GapTheory.Lat.br_mem_lieLat hy hz, fun _ => LieArith.preserves_one, hd⟩,
          W.iso, fun x _ => GapTheory.Lat.stab_lieLat (W.mem x).1, Mdl.rec' _ W.uL_map,
          fun w hw => W.model.int w (hoff w hw), fun w hw => W.model.back w (hoff w hw), hdm⟩
      exact T.absorb1 hD hden hA hdet hK Mdl.cert hN hZ x }

end

theorem kitC (A : Amb) : KitC A := by
  obtain ⟨e₀, c₀, p₀, he₀, H⟩ := exists_cstA A.n
  obtain ⟨N, hN⟩ := WeightModel.HW.exists_bnd A.n
  obtain ⟨f, c, hf, hc, H'⟩ := exists_idxE N A.n A.n.factorial
  let K : ℝ := log (c₀ ^ A.n.factorial : ℕ) + log A.n.factorial
  have hK0 : 0 ≤ K := add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  refine ⟨e₀ * f * e₀, p₀, c + K + 1, by positivity, by positivity, fun P r γ G z b hb hfit => ?_⟩
  have hsm : Sm G.S := WeightModel.HW.sm_rsysOf G.C.b
  have hD : G.S.r + G.S.m ≤ A.n := G.R.card_eq.trans_le (GapTheory.dim_le_n P)
  obtain ⟨he, hcc, hK⟩ := H G.S hD hsm
  let W := Mdl.ofFit (r := r) ((WeightModel.HW.can G.C).twist z) hsm hb hfit
  have hC : W.HasCtl := Mdl.hasCtl_ofFit _ hsm hb hfit
  have hdeg := LieArith.finrank_SF_le G
  have hY := H' A P _ _ W.ι _ _ (bk W.S) b W.Y W.u (hN _ hD hsm).1 (show G.S.r ≤ _ by omega) hdeg hb hC
  have h1 : 1 ≤ bud (LieArith.SF (r.σ γ)) b := by
    have := logN_nonneg b; have := log_nonneg (LieArith.one_le_dsc (K := LieArith.SF (r.σ γ)))
    unfold bud; linarith [P.one_le_deg]
  have h2 : logN b ≤ bud (LieArith.SF (r.σ γ)) b := by
    have := log_nonneg (LieArith.one_le_dsc (K := LieArith.SF (r.σ γ)))
    unfold bud; linarith [P.one_le_deg]
  have h3 : K ≤ K * bud (LieArith.SF (r.σ γ)) b := le_mul_of_one_le_right hK0 h1
  have h4 : 0 ≤ c * bud (LieArith.SF (r.σ γ)) b := mul_nonneg hc (by linarith)
  refine ⟨kitOf W hC he hcc (hK _ _ _) hY (E₂ := log (c₀ ^ A.n.factorial : ℕ))
    (E₃ := log A.n.factorial) ?_ ?_ (by simp only [K] at h3; linarith) (by change logN b ≤ _; linarith) (by linarith)⟩
  · rcases Nat.eq_zero_or_pos c₀ with rfl | h0
    · rcases Nat.eq_zero_or_pos (Module.finrank P.k (LieArith.SF (r.σ γ))) with e | e
      · rw [e]; simp
      · rw [zero_pow e.ne']; simpa using log_natCast_nonneg _
    · exact log_le_of_le (pow_ne_zero _ h0.ne') (Nat.pow_le_pow_right h0 hdeg)
  · exact log_le_of_le (Nat.factorial_ne_zero _) (Nat.factorial_le (by change G.S.m ≤ _; omega))

/-- The abstract cover. -/
theorem shellC (A : Amb) : ShellC A := shellC_of_kit (kitC A)

end

end Shared.Asm
