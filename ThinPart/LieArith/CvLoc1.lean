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

public import ThinPart.LieArith.CvAbs1
public import ThinPart.LieArith.CvAbs
public import Mathlib.RingTheory.Frobenius

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Absorption of certified fixed points at good primes -/

open NumberField
open WeightModel.HW (Vld nn tm bk tm_bd)
open Shared (chr IsLattice)
open Shared.Tor (Pm Dp Dm Dv Ig Cg rc gI mv mem_mv dm_mv Orb exists_res)
open Shared.Exp (und rc_und exists_over)
open LevelTheory.Place (ofPrime)
open LevelTheory.Loc.Site (cr)
open LevelTheory.Sh (base redX Fills)

section Gal
variable {k : Type} [Field k] [NumberField k] {L : Type} [Field L] [NumberField L] [Algebra k L]

/-- A Galois automorphism as a ring homomorphism. -/
abbrev gh (σ : L ≃ₐ[k] L) : L →+* L := σ

theorem gh_alg {m : ℕ} (σ : L ≃ₐ[k] L) (A : Mat m k) :
    (A.map (algebraMap k L)).map (gh σ) = A.map (algebraMap k L) :=
  Matrix.ext fun _ _ => σ.commutes _

/-- The twist induced by `σ`. -/
def twL {m : ℕ} (σ : L ≃ₐ[k] L) (C : (Mat m L)ˣ) : Mat m L := twU (gh σ) C

theorem twL_mul {m : ℕ} (σ : L ≃ₐ[k] L) (C : (Mat m L)ˣ) (g : (Mat m k)ˣ) :
    twL σ (C * mu (algebraMap k L) g) = twL σ C := by
  rw [twL, twL, twU_eq, twU_eq, map_mul, _root_.mul_inv_rev, show mu (gh σ) (mu (algebraMap k L) g) =
    mu (algebraMap k L) g from Units.ext (gh_alg σ _), mul_assoc, mul_inv_cancel_left]

variable [IsGalois k L]

theorem orb_of_und {w w' : Pm L} (e : und k w' = und k w) : Orb k w w' := by
  open scoped Pointwise in
  obtain ⟨σ, h⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 k) (𝓞 L) (L ≃ₐ[k] L)
    w.asIdeal w'.asIdeal (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e.symm)
  refine ⟨σ, IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => ?_)⟩
  obtain ⟨a, rfl⟩ := (gI σ).surjective a
  rw [mem_mv, h]
  exact (Ideal.smul_mem_pointwise_smul_iff (a := σ)).symm

variable (k) in
/-- A Frobenius element at `w`. -/
theorem exists_frb (w : Pm L) : ∃ σ : L ≃ₐ[k] L, mv σ w = w ∧ ∀ {E : Type} [Field E] (r : Rd w E)
    {m : ℕ} {A : Mat m L}, Dm w 0 A → r.m (A.map (gh σ)) = fq (Rv (und k w)) (r.m A) := by
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) (L ≃ₐ[k] L) w.asIdeal
  have hq : Nat.card (Rv (und k w)) = Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) := by
    rw [Nat.card_eq_fintype_card, LevelTheory.Loc.card_res, LevelTheory.Place.ofPrime_q,
      Ideal.absNorm_eq_natCard]; rfl
  have hle : (mv σ w).asIdeal ≤ w.asIdeal := fun a ha => by
    obtain ⟨a, rfl⟩ := (gI σ).surjective a
    exact hσ.le_comap ((mem_mv σ w a).1 ha)
  have e : mv σ w = w := IsDedekindDomain.HeightOneSpectrum.ext
    ((mv σ w).isMaximal.eq_of_le w.isPrime.ne_top hle)
  have hd : ∀ {i x}, Dp w i (σ x) ↔ Dp w i x := fun {i x} => by
    conv_lhs => rw [← e]
    exact Shared.Tor.dp_mv σ w i x
  refine ⟨σ, e, fun r m A hA => ?_⟩
  have hA' : Dm w 0 (A.map (gh σ)) := fun i j => hd.2 (hA i j)
  rw [r.m_eq hA', r.m_eq hA]
  refine Matrix.ext fun i j => ?_
  simp only [fq, map_apply, hq]
  obtain ⟨a, ha⟩ := exists_res (hA i j)
  let a' : Ow w := ⟨a, Shared.Tor.dp_coe w a⟩
  have h1 : r.ρ (lm hA i j) = r.ρ a' := sub_eq_zero.1 (by rw [← map_sub, r.zero]; exact ha)
  rw [h1, ← map_pow, ← sub_eq_zero, ← map_sub, r.zero]
  have h2 : Dp w 1 (σ a - (a : L) ^ Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k))) := by
    have := (Shared.Tor.dp_one_coe (w := w) (a := gI σ a - a ^ _)).2 (hσ a)
    rwa [show ((gI σ a - a ^ Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) : 𝓞 L) : L) =
      σ a - (a : L) ^ Nat.card (𝓞 k ⧸ w.asIdeal.under (𝓞 k)) by simp; try rfl] at this
  have h3 : Dp w 1 (σ (A i j) - σ a) := by rw [← map_sub]; exact hd.2 ha
  have := h3.trans h2
  change Dp w 1 (σ (A i j) - _)
  simpa [a'] using this

end Gal

/-! ### Reduction of intertwiners -/

section Red
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {L : Type} [Field L] [NumberField L]
  {w : Pm L} {E : Type} [Field E] (r : Rd w E)

/-- A primitive multiple of an intertwiner on the rows of one block. -/
theorem exists_prim {U : Mat D L} {T : Mat (nn S) L} {i : Fin S.r} (hT : Itw h U T)
    (hn : Nz i T) : ∃ T' : Mat (nn S) L, Itw h U T' ∧ Dm w 0 T' ∧ Nz i (r.m T') ∧
      ∀ A A' : Mat (nn S) L, A ∈ WeightModel.HW.bd S L → T * A' = A * T → T' * A' = A * T' := by
  obtain ⟨p, q, h0, hd⟩ := Shared.Tor.exists_exact_m w (nz_iff.1 hn)
  have hi : Dm w 0 ((rows i T p q)⁻¹ • rows i T) :=
    (Shared.Tor.dm_smul_iff (inv_ne_zero h0)).2 (by rwa [Shared.Tor.ord_inv h0, sub_neg_eq_add, zero_add])
  refine ⟨_, (hT.rows i).smul _, hi, ⟨p, q, ?_, ?_⟩, fun A A' hA e => ?_⟩
  · by_contra e; rw [rows_apply, if_neg e] at h0; exact h0 rfl
  · rw [r.m_eq hi, map_apply, Ne, r.zero]
    change ¬ Dp w 1 ((rows i T p q)⁻¹ * rows i T p q)
    rw [inv_mul_cancel₀ h0, Shared.Tor.dp_iff one_ne_zero, Shared.Tor.ord_one]; simp
  · rw [smul_mul_assoc, mul_smul_comm, rows_mul', e, rows_mul hA]

theorem Itw.red (hd : ¬ rc w ∣ den h) {U : Mat D L} {T : Mat (nn S) L} (hU : Dm w 0 U)
    (hT : Dm w 0 T) (H : Itw h U T) : Itw h (r.m U) (r.m T) := fun l => by
  let x : Vec D (Ow w) := Pi.single l 1
  let y : Vec D (Ow w) := lm hU *ᵥ x
  have ex : (Ow w).subtype ∘ x = Pi.single l 1 := comp_single _ _
  have ex' : r.ρ ∘ x = Pi.single l 1 := comp_single _ _
  have ey : (Ow w).subtype ∘ y = U *ᵥ Pi.single l 1 := by rw [← ex]; exact (Cst.mv _ _ _).symm
  have ey' : r.ρ ∘ y = r.m U *ᵥ Pi.single l 1 := by
    rw [← ex', r.m_eq hU]; exact (Cst.mv _ _ _).symm
  have t1 : ∀ z, ((cstO hd).τ z).map (Ow w).subtype = tm h L ((Ow w).subtype ∘ z) := fun z => by
    rw [← Cst.τ_map, ← Cst.τ_of, Cst.τ, Cst.τ, (cstO_up hd).1]
  have t2 : ∀ z, ((cstO hd).τ z).map r.ρ = tm h E (r.ρ ∘ z) := fun z => by
    rw [← Cst.τ_map, ← Cst.τ_of, Cst.τ, Cst.τ, (cstO_rd r hd).1]
  have := H l
  rw [← ey, ← ex, ← t1, ← t1, ← lm_up hT, ← Matrix.map_mul, ← Matrix.map_mul] at this
  rw [← ey', ← ex', ← t2, ← t2, r.m_eq hT, ← Matrix.map_mul, ← Matrix.map_mul, up_inj this]

theorem Cert.red (hd : ¬ rc w ∣ den h) {U : Mat D L} {A A' : Mat (nn S) L} (hU : Dm w 0 U)
    (hA : Dm w 0 A) (hA' : Dm w 0 A') (hb : A ∈ WeightModel.HW.bd S L) (H : Cert h U A A') :
    Cert h (r.m U) (r.m A) (r.m A') := fun i => by
  obtain ⟨T, h1, h2, h3⟩ := H i
  obtain ⟨T', h1, hT, h2, h4⟩ := exists_prim r h1 h2
  exact ⟨_, h1.red r hd hU hT, h2, by rw [← r.m_mul hT hA', ← r.m_mul hA hT, h4 _ _ hb h3]⟩

end Red

/-! ### Absorption -/

section Abs
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L] [Algebra k L] [IsGalois k L]
  {hv : Vld h} {M : Submodule (𝓞 k) (Vec D k)} {hM : IsLattice M} {c : Bracket D k}
  {B : (Mat D L)ˣ} {X : Type} [Group X] {ρ : X →* (Mat D k)ˣ} {u : X →* (Mat (nn S) L)ˣ}
  {v : Pm k}

/-- **Absorption of fixed points at a good prime.** -/
theorem At.absorb1 {e : ℕ} (T : At hv hM c B ρ u v) (hD : D ≤ chr v) (hd : ¬ chr v ∣ den h)
    (hA : Abs1 hv (Rv v)) (hdet : Det hv (Ev' v)) (hK : Ker hv (Ev' v) e)
    (hcert : ∀ (σ : L ≃ₐ[k] L) x, Cert h (twL σ B⁻¹) (u x : Mat (nn S) L)
      ((u x : Mat (nn S) L).map (gh σ)))
    {Z N : Subgroup X} (hN : ∀ x, (∀ w, und k w = v → Cg w 1 (u x)) → x ∈ N)
    (hZ : Fills M ρ c v Z) (x : X) : x ∈ Z ⊔ N := by
  have hd' : ∀ w : Pm L, und k w = v → ¬ rc w ∣ den h := by rintro w rfl; rwa [← rc_und (k := k)]
  obtain ⟨w, rfl⟩ := exists_over (L := L) v
  obtain ⟨r⟩ := nonempty_rdE (k := k) w
  obtain ⟨σ, hσ, hf⟩ := exists_frb k w
  have hdm : ∀ {m : ℕ} {A : Mat m L}, Dm w 0 A → Dm w 0 (A.map (gh σ)) := fun hA => by
    have := (dm_mv σ w 0 _).2 hA; rwa [hσ] at this
  set C := B⁻¹ * mu (algebraMap k L) (Bv hM (und k w)) with hC
  have hCi : Ig w C := T.igC rfl (hd' w rfl)
  have hCi' : Ig w (mu (gh σ) C) := ⟨hdm hCi.1, hdm hCi.2⟩
  have hfc : FCert h (Rv (und k w)) (r.u hCi : Mat D _) (T.π rfl r x) := by
    have h1 := hcert σ x
    rw [← twL_mul σ B⁻¹ (Bv hM (und k w)), ← hC, twL, twU_eq] at h1
    have h2 := h1.red r.toRd (hd' w rfl) (hCi.mul hCi'.inv).1 (T.dm w rfl x)
      (hdm (T.dm w rfl x)) (T.rec' x).bd
    have e1 : r.m ((mu (gh σ) C)⁻¹ : (Mat D L)ˣ) = (fq (Rv (und k w)) (r.m (C : Mat D L)))⁻¹ := by
      rw [← hf r.toRd hCi.1, ← coe_mu, ← r.coe_u hCi', ← coe_units_inv]; exact r.m_eq hCi'.2
    rw [hf r.toRd (T.dm w rfl x), Units.val_mul, r.m_mul hCi.1 hCi'.inv.1, e1] at h2
    rw [r.coe_u]; exact h2
  obtain ⟨y, hy, ey⟩ : ∃ y ∈ Z, T.π rfl r y = T.π rfl r x :=
    hA _ T.site.semi _ (T.iso_red rfl (hd' w rfl) r) (Z.toSubmonoid.map (T.π rfl r))
      (fun a ha => by
        obtain ⟨y, hy, ea⟩ := (LevelTheory.Sh.fills_iff_red T.site hD).1 hZ a ha
        rw [← ea]; exact ⟨_, ⟨y, hy, rfl⟩, T.rec_red rfl (hd' w rfl) r y⟩) _ _
      (T.rec_red rfl (hd' w rfl) r x) hfc
  have e1 : redX M hM ρ T.hs (und k w) y = redX M hM ρ T.hs (und k w) x := by
    have r1 := T.rec_red rfl (hd' w rfl) r y
    exact Units.ext (map_injective (ιv _).injective
      (cju_inj _ ((hK _ _ _ _ r1 (T.rec_red rfl (hd' w rfl) r x)).2 ey)))
  have e2 : x * y⁻¹ ∈ N := hN _ fun w' hw' => by
    obtain ⟨τ, rfl⟩ := orb_of_und hw'
    have h0 : Cg w 1 (u (x * y⁻¹)) := by
      rw [← T.cg_iff rfl r, map_mul, ← ey, ← map_mul, mul_inv_cancel, map_one]
    have h0' : Cg (mv τ w) 1 (mu (gh τ) (u (x * y⁻¹))) := by
      have := (dm_mv τ w 1 _).2 h0
      rwa [Matrix.map_sub _ (map_sub τ), Matrix.map_one _ (map_zero _) (map_one _)] at this
    obtain ⟨r'⟩ : Nonempty (RdE (mv τ w) (und k w)) := hw' ▸ nonempty_rdE (mv τ w)
    have r1 := T.rec_red hw' (hd' _ hw') r' (x * y⁻¹)
    rw [map_mul (redX M hM ρ T.hs _), map_inv (redX M hM ρ T.hs _), e1, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), cju_one] at r1
    have hz := T.dm _ hw' (x * y⁻¹)
    have hz' : r'.m (mu (gh τ) (u (x * y⁻¹)) : Mat (nn S) L) = 1 := by
      rw [← r'.m_one]; exact (r'.m_eq_iff (h0'.ig le_rfl).1 Shared.Tor.dm_one).2 h0'
    rw [← T.cg_iff hw' r']
    refine hdet _ r1 fun i => ?_
    obtain ⟨M, h1, h2, h3⟩ := hcert τ (x * y⁻¹) i
    obtain ⟨M', -, hM', h2, h4⟩ := exists_prim r'.toRd h1 h2
    refine ⟨_, h2, ?_⟩
    have := congrArg r'.m (h4 _ _ (T.rec' _).bd h3)
    rwa [r'.m_mul hz hM', r'.m_mul hM' (show Dm _ 0 ((u (x * y⁻¹) : Mat (nn S) L).map (gh τ)) from (h0'.ig le_rfl).1), show r'.m ((u (x * y⁻¹) : Mat (nn S) L).map (gh τ)) = 1 from hz', mul_one, eq_comm] at this
  rw [← inv_mul_cancel_right x y]
  exact mul_mem (Subgroup.mem_sup_right e2) (Subgroup.mem_sup_left hy)

end Abs

end

end LieArith.Cv
