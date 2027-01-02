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

public import SuperApproximation.Setup.AdSys
public import SuperApproximation.Setup.Base
public import SuperApproximation.Local.Span

/-!
# Comparing the given embedding with the adjoint representation near `1`

For `g` with `U = g - 1` and `V = Ad g - 1`, the errors `off U = U - emb (co U)` and
`V - act U` are quadratically small, and `U` is recovered from `V` up to these errors.
For logarithms the errors vanish.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_nat sc_sub)
open Calculus.Ad (tp vp PVec Ds Dv ds_smul_dp mat_ind vec_ind un un_ad evAt evAt_apply tp_mulVec
  vp_single Vq Vq_eq adq adq_vp)
open ProductTheory (ev MVan mdir)

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-- The `j`-th standard basis vector. -/
abbrev eb {D : ℕ} (j : Fin D) : QVec D := Pi.single j 1

theorem intV_eb {D : ℕ} (j : Fin D) : IntV (eb j) := fun i => by
  rw [eb, Pi.single_apply]; split_ifs <;> rfl

theorem dp_of_cols {p D : ℕ} [Fact p.Prime] {i : ℤ} {A : PMat p D}
    (h : ∀ j, Dv i (A *ᵥ vp p (eb j))) : Dp i A := fun a b => by
  have := h b a
  rwa [vp_single, mulVec_single_one] at this

theorem dv_col {p D : ℕ} [Fact p.Prime] {i : ℤ} {A : PMat p D} (h : Dp i A) (j : Fin D) :
    Dv i (A *ᵥ vp p (eb j)) := (Dv.mulVec' h (Calculus.Ad.dv_vp_int (intV_eb j))).mono (by omega)

namespace AdSys
variable {Γ : Subgroup (GL (Fin d) ℚ)} (S : AdSys Γ)

/-- The part of a matrix off the Lie algebra. -/
def off : QMat d →ₗ[ℚ] QMat d := LinearMap.id - S.emb ∘ₗ S.co

/-- The adjoint operator of the coordinates of a matrix. -/
def act : QMat d →ₗ[ℚ] QMat S.𝔤.D := S.𝔤.ad ∘ₗ S.co

/-- The matrix with a given adjoint operator. -/
def back : QMat S.𝔤.D →ₗ[ℚ] QMat d := S.emb ∘ₗ un S.𝔤

/-- The bracket with `emb e_j`, in coordinates. -/
def col (j : Fin S.𝔤.D) : QMat d →ₗ[ℚ] QVec S.𝔤.D := S.co ∘ₗ (brB ℚ d).flip (S.emb (eb j))

/-- The operator `x ↦ co [U, emb x]`. -/
def cols : QMat d →ₗ[ℚ] QMat S.𝔤.D where
  toFun U := Matrix.of fun i j => S.col j U i
  map_add' U V := by ext i j; simp
  map_smul' r U := by ext i j; simp

theorem cols_mulVec (U : QMat d) (j : Fin S.𝔤.D) : S.cols U *ᵥ eb j = S.col j U := by
  rw [mulVec_single_one]; rfl

theorem off_apply (U : QMat d) : S.off U = U - S.emb (S.co U) := rfl

theorem off_emb (x : QVec S.𝔤.D) : S.off (S.emb x) = 0 := by
  rw [off_apply, S.co_emb, sub_self]

theorem cols_emb (x : QVec S.𝔤.D) : S.cols (S.emb x) = S.𝔤.ad x := by
  ext i j
  rw [mat_apply_eq (S.𝔤.ad x), ← S.co_emb (S.𝔤.ad x *ᵥ _), S.emb_ad]; rfl

theorem act_eq (U : QMat d) : S.act U = S.cols U - S.cols (S.off U) := by
  rw [off_apply, map_sub, cols_emb, sub_sub_cancel]; rfl

theorem back_act (U : QMat d) : S.back (S.act U) = U - S.off U := by
  rw [off_apply, sub_sub_cancel]
  change S.emb (un S.𝔤 (S.𝔤.ad _)) = _
  rw [un_ad]

theorem mul_emb {g : GL (Fin d) ℚ} (hg : g ∈ Γ) (x : QVec S.𝔤.D) :
    (g : QMat d) * S.emb x = S.emb (S.op g *ᵥ x) * g := by
  rw [S.emb_op hg, AdQ, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem col_sub {g : GL (Fin d) ℚ} (hg : g ∈ Γ) (j : Fin S.𝔤.D) :
    S.col j ((g : QMat d) - 1) - (S.op g - 1) *ᵥ eb j =
      S.co (S.emb ((S.op g - 1) *ᵥ eb j) * ((g : QMat d) - 1)) := by
  conv_lhs => rw [← S.co_emb ((S.op g - 1) *ᵥ eb j), col, LinearMap.comp_apply, ← map_sub]
  congr 1
  change ((g : QMat d) - 1) * S.emb (eb j) - S.emb (eb j) * ((g : QMat d) - 1) - _ = _
  rw [sub_mulVec, one_mulVec, map_sub]
  have := S.mul_emb hg (eb j)
  simp only [sub_mul, mul_sub, mul_one, one_mul, this]
  abel

/-- Equations whose derivatives cut out the Lie algebra. -/
theorem exists_eqs : ∃ F : Fin d → Fin d → QPoly d, ∀ i j, MVan (mq Γ) (F i j) ∧
    ∀ u, mdir 1 u (F i j) = S.off u i j := by
  have : ∀ i j, ∃ f : QPoly d, MVan (mq Γ) f ∧ ∀ u, mdir 1 u f = S.off u i j := fun i j =>
    exists_dQ (entryLinearMap ℚ ℚ i j ∘ₗ S.off) fun x hx => by
      change S.off x i j = 0
      rw [off_apply, S.emb_co x hx, sub_self]; rfl
  choose F hF using this
  exact ⟨F, hF⟩

section P
variable {p : ℕ} [Fact p.Prime]

/-- The error between the two embeddings. -/
def err (U : PMat p d) (V : PMat p S.𝔤.D) : PMat p S.𝔤.D := V - mmQ S.act U

theorem err_eq (U : PMat p d) (V : PMat p S.𝔤.D) :
    S.err U V = (V - mmQ S.cols U) + mmQ S.cols (mmQ S.off U) := by
  rw [err, mat_ind (mmQ S.act) (mmQ S.cols - mmQ S.cols ∘ₗ mmQ S.off) (fun x => by
    simp [act_eq]) U]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]; abel

theorem recon (U : PMat p d) (V : PMat p S.𝔤.D) :
    U = mmQ S.off U + mmQ S.back (V - S.err U V) := by
  rw [err, sub_sub_cancel]
  exact mat_ind LinearMap.id (mmQ S.off + mmQ S.back ∘ₗ mmQ S.act) (fun x => by
    simp [back_act]) U

theorem cols_col (U : PMat p d) (j : Fin S.𝔤.D) :
    mmQ S.cols U *ᵥ vp p (eb j) = mvQ (S.col j) U :=
  mat_ind (evAt _ ∘ₗ mmQ S.cols) (mvQ (S.col j)) (fun x => by
    rw [LinearMap.comp_apply, evAt_apply, mmQ_tp, tp_mulVec, cols_mulVec, mvQ_tp]) U

theorem back_mem (U : PMat p d) : mmQ S.act U ∈ Vq p S.𝔤 :=
  ⟨mvQ S.co U, mat_ind (adq p S.𝔤 ∘ₗ mvQ S.co) (mmQ S.act) (fun x => by simp [act]) U⟩

end P

end AdSys

/-- A group mapped to `Γ`, with both representations over `ℤ[1/q₀]`. -/
structure Cmp {Γ : Subgroup (GL (Fin d) ℚ)} (S : AdSys Γ) (q₀ : ℕ) (G : Type) [Group G] where
  σ : G →* GL (Fin d) ℚ
  ρ : G →* GL (Fin S.𝔤.D) ℚ
  mem : ∀ g, σ g ∈ Γ
  ρ_eq : ∀ g, glMat (ρ g) = S.op (σ g)
  σ_int : ∀ g, InGL q₀ (σ g)
  ρ_int : ∀ g, InGL q₀ (ρ g)

/-- The comparison for a subgroup. -/
def AdSys.cmp {Γ Δ : Subgroup (GL (Fin d) ℚ)} (S : AdSys Γ) {q₀ : ℕ} (hq : 1 ≤ q₀)
    (hle : Δ ≤ Γ) (hΔ : Δ ≤ Expansion.glS q₀ d) : Cmp S q₀ Δ :=
  ⟨Δ.subtype, S.rep hle, fun g => hle g.2, fun _ => rfl, fun g => hΔ g.2, S.rep_int hle hq hΔ⟩

namespace Cmp
variable {Γ : Subgroup (GL (Fin d) ℚ)} {S : AdSys Γ} {q₀ : ℕ} {G : Type} [Group G]
  (T : Cmp S q₀ G)

/-- Kernels in the given embedding. -/
abbrev kO : ℕ → Subgroup G := kfam T.σ T.σ_int
/-- Kernels in the adjoint representation. -/
abbrev kA : ℕ → Subgroup G := kfam T.ρ T.ρ_int

variable (p : ℕ) [Fact p.Prime]

/-- `g` over `ℚ_p`. -/
abbrev oP : G →* PMat p d := pRep T.σ p
/-- `Ad g` over `ℚ_p`. -/
abbrev aP : G →* PMat p S.𝔤.D := pRep T.ρ p

theorem oP_apply (g : G) : T.oP p g = tp p (glMat (T.σ g)) := rfl
theorem aP_apply (g : G) : T.aP p g = tp p (S.op (T.σ g)) := congrArg (tp p) (T.ρ_eq g)

/-- The comparison estimates at `p` with loss `c`. -/
structure Good (c : ℕ) : Prop where
  quad : ∀ (a : ℤ) (g : G), 0 ≤ a → Dp a (T.oP p g - 1) → Dp a (T.aP p g - 1) →
    Dp (a + a - c) (mmQ S.off (T.oP p g - 1)) ∧
      Dp (a + a - c) (S.err (T.oP p g - 1) (T.aP p g - 1))
  lip : ∀ (b : ℤ) U V, Dp b U → Dp b V →
    Dp (b - c) (mmQ (p := p) S.off U) ∧ Dp (b - c) (S.err U V)
  recov : ∀ (b : ℤ) U V, Dp b (mmQ (p := p) S.off U) → Dp b (S.err U V) → Dp b V →
    Dp (b - c) U

variable {p}

theorem bnd_off (S : AdSys Γ) : Bnd fun c p _ => ∀ (a : ℤ), ∀ g ∈ Γ, 0 ≤ a →
    Dp a (tp p (g : QMat d) - 1) → Dp (a + a - c) (mmQ S.off (tp p (g : QMat d) - 1)) := by
  obtain ⟨F, hF⟩ := S.exists_eqs
  refine (Bnd.all fun i => Bnd.all fun j => bnd_taylor (F i j)).imp fun c p _ h a g hg ha hU => ?_
  intro i j
  have hd : dL (F i j) (tp p (g : QMat d) - 1) = mmQ S.off (tp p (g : QMat d) - 1) i j :=
    mat_ind (dL (F i j)) (entryLinearMap ℚ_[p] ℚ_[p] i j ∘ₗ mmQ S.off) (fun x => by
      rw [dL_apply, dP_tp, (hF i j).2]; simp) _
  have h2 := ((h i j).2 a _ ha hU).2
  have h0 : ev (1 : QMat d) (F i j) = 0 := mvan_mq.1 (hF i j).1 1 Γ.one_mem
  rw [add_sub_cancel, evP_tp, evP_one, mvan_mq.1 (hF i j).1 g hg, h0, ← dL_apply, hd] at h2
  rw [Rat.cast_zero, sub_zero, zero_sub] at h2
  exact (neg_neg (_ : ℚ_[p])).subst (motive := Ds _) h2.neg

theorem bnd_cols : Bnd fun c p _ => ∀ (a : ℤ) (g : G), Dp a (T.oP p g - 1) →
    Dp a (T.aP p g - 1) → Dp (a + a - c) (T.aP p g - 1 - mmQ S.cols (T.oP p g - 1)) := by
  refine ((bnd_vmQ S.emb).and (bnd_mvQ S.co)).scale 2 fun c c' p _ hc ⟨h1, h2⟩ a g hU hV => ?_
  refine dp_of_cols fun j => ?_
  have e : (T.aP p g - 1 - mmQ S.cols (T.oP p g - 1)) *ᵥ vp p (eb j) =
      -mvQ S.co (vmQ S.emb ((T.aP p g - 1) *ᵥ vp p (eb j)) * (T.oP p g - 1)) := by
    rw [sub_mulVec, S.cols_col, T.aP_apply, oP_apply, ← map_one (tp p), ← map_one (tp p),
      ← map_sub, ← map_sub, tp_mulVec, mvQ_tp, vmQ_vp, ← map_mul, mvQ_tp,
      ← Calculus.Ad.vp_neg, ← Calculus.Ad.vp_sub, ← S.col_sub (T.mem g), neg_sub]
  rw [e]
  intro i
  exact ((h2 _ _ ((h1 _ _ (dv_col hV j)).mul hU)).mono (by omega) i).neg

theorem bnd_good : Bnd fun c p _ => T.Good p c := by
  refine ((((bnd_off S).and T.bnd_cols).and ((bnd_mmQ S.off).and (bnd_mmQ S.act))).and
    ((bnd_mmQ S.cols).and (bnd_mmQ S.back))).scale 2 fun c c' p _ hc
      ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ => ⟨fun a g ha hU hV => ?_, fun b U V hU hV => ?_,
        fun b U V e1 e2 hV => ?_⟩
  · have e1 := h1 a _ (T.mem g) ha hU
    refine ⟨e1.mono (by omega), ?_⟩
    rw [S.err_eq]
    exact ((h2 a g hU hV).mono (by omega)).add ((h5 _ _ e1).mono (by omega))
  · exact ⟨(h3 _ _ hU).mono (by omega),
      (hV.mono (by omega)).sub ((h4 _ _ hU).mono (by omega))⟩
  · rw [S.recon U V]
    exact (e1.mono (by omega)).add ((h6 _ _ (hV.sub e2)).mono (by omega))

theorem pow_sc {D : ℕ} (f : G →* PMat p D) {g : G} (hg : Dp 2 (f g - 1)) (k : ℕ) :
    Dp (k + 2) (f (g ^ p ^ k) - 1) ∧
      Dp (k + k) (f (g ^ p ^ k) - 1 - sc k (plog (f g))) := by
  have h := dp_sc_nat k (Calculus.dp_plog le_rfl hg)
  rw [map_pow]
  nth_rw 1 [← Calculus.pexp_plog hg]
  nth_rw 2 [← Calculus.pexp_plog hg]
  rw [pexp_pow_sc (Calculus.dp_plog le_rfl hg)]
  exact ⟨Calculus.dp_pexp (by omega) h, (Calculus.dp_pexp_rem (by omega) h).mono (by omega)⟩

/-- For logarithms the errors vanish. -/
theorem Good.log {c : ℕ} (H : T.Good p c) {g : G} (hU : Dp 2 (T.oP p g - 1))
    (hV : Dp 2 (T.aP p g - 1)) :
    mmQ S.off (plog (T.oP p g)) = 0 ∧ S.err (plog (T.oP p g)) (plog (T.aP p g)) = 0 := by
  set X := plog (T.oP p g)
  set Y := plog (T.aP p g)
  have key : ∀ k : ℕ, Dp (k + k - (c + c)) (sc k (mmQ S.off X)) ∧
      Dp (k + k - (c + c)) (sc k (S.err X Y)) := fun k => by
    obtain ⟨u1, u2⟩ := pow_sc (T.oP p) hU k
    obtain ⟨v1, v2⟩ := pow_sc (T.aP p) hV k
    obtain ⟨e1, e2⟩ := H.quad (k + 2) _ (by omega) u1 v1
    obtain ⟨f1, f2⟩ := H.lip _ _ _ u2 v2
    rw [map_sub, sc_map] at f1
    have : S.err (T.oP p (g ^ p ^ k) - 1 - sc k X) (T.aP p (g ^ p ^ k) - 1 - sc k Y) =
        S.err (T.oP p (g ^ p ^ k) - 1) (T.aP p (g ^ p ^ k) - 1) - sc k (S.err X Y) := by
      simp only [AdSys.err, map_sub, sc_map, sc_sub]; abel
    rw [this] at f2
    exact ⟨by simpa using (e1.mono (j := k + k - (c + c)) (by omega)).sub (f1.mono (by omega)),
      by simpa using (e2.mono (j := k + k - (c + c)) (by omega)).sub (f2.mono (by omega))⟩
  exact ⟨eq_zero_of_sc _ fun k => (key k).1, eq_zero_of_sc _ fun k => (key k).2⟩

/-- The logarithm of a deep element of the adjoint representation lies in `ad 𝔤`. -/
theorem log_mem (hq : ¬ p ∣ q₀) (g : G) (hV : Deep 16 (toP p (glMat (T.ρ g)) - 1)) :
    plog (toP p (glMat (T.ρ g))) ∈ S.𝔤.adP p := by
  obtain ⟨c, H⟩ := T.bnd_good.get p
  have hV' : Dp 2 (T.aP p g - 1) := (Calculus.deep_iff.1 hV).mono (by omega)
  obtain ⟨m, hm, hU⟩ := exists_pow_dp T.σ T.σ_int hq 2 g
  have hV2 : Dp 2 (T.aP p (g ^ m) - 1) := by
    rw [map_pow, ← Calculus.pexp_plog hV', Calculus.pexp_pow (Calculus.dp_plog le_rfl hV')]
    exact Calculus.dp_pexp le_rfl ((Calculus.dp_plog le_rfl hV').nsmul m)
  have : plog (T.aP p (g ^ m)) ∈ Vq p S.𝔤 := by
    rw [sub_eq_zero.1 (H.log T hU hV2).2]; exact S.back_mem _
  rw [map_pow, plog_pow hV', ← Nat.cast_smul_eq_nsmul ℚ_[p],
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hm.ne')] at this
  rwa [Vq_eq]

/-- At deep elements the adjoint representation controls the embedding. -/
theorem Good.small {c : ℕ} (H : T.Good p c) {g : G} (hU : Dp 2 (T.oP p g - 1))
    (hV : Dp 2 (T.aP p g - 1)) {n : ℤ} (hn : 2 + c ≤ n) (h : Dp n (T.aP p g - 1)) :
    Dp (n - c) (T.oP p g - 1) := by
  obtain ⟨e1, e2⟩ := H.log T hU hV
  have hX : Dp (n - c) (plog (T.oP p g)) :=
    H.recov n _ _ (e1 ▸ Dp.zero _) (e2 ▸ Dp.zero _) (Calculus.dp_plog (by omega) h)
  rw [← Calculus.pexp_plog hU]
  exact Calculus.dp_pexp (by omega) hX

/-- Without loss, one deeper layer in the adjoint representation gives one in the embedding. -/
theorem Good.agree (H : T.Good p 0) {g : G} {n : ℤ} (hn : 1 ≤ n) (hU : Dp n (T.oP p g - 1))
    (hV : Dp (n + 1) (T.aP p g - 1)) : Dp (n + 1) (T.oP p g - 1) := by
  obtain ⟨e1, e2⟩ := H.quad n g (by omega) hU (hV.mono (by omega))
  simpa using H.recov (n + 1) _ _ (e1.mono (by omega)) (e2.mono (by omega)) hV

end Cmp

end

end ModelSetup
