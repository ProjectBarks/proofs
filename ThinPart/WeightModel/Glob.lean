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

public import ThinPart.WeightModel.Proj

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # A canonical model compatible with the Lie lattice up to a controlled modulus -/

open Real NumberField
open Shared (Amb Arith Rat)
open GapTheory.Lat (Bd lieLat mem_lieLat br_mem_lieLat rat_mem_lieLat stab_lieLat ad_rat int_tr
  sum_smul_mem un one_le_un trProf_mul_le bd_tr bd_lam pow_map exists_seed seedE span_orbit
  displ_inv' logN_le)
open OrbitGeom (displ displ_mul2)

/-! ### The interface -/

section Fit
variable {S : RSys} {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] {c : Bracket D L} {R : RFr S c}

/-- Compatibility of the model `X` with the lattice `M` over `k` up to the factor `b`. -/
structure Fit (X : Can R) (M : Submodule (𝓞 k) (Vec D k)) (b : 𝓞 k) : Prop where
  /-- The columns of `B`, times `b`, lie in the span of `M`. -/
  fwd : ∀ i, algebraMap k L b • ((X.B : Mat D L) *ᵥ Pi.single i 1) ∈ exL L M
  /-- The coordinates in the basis `B` of vectors of `M`, times `b`, are integral. -/
  bwd : ∀ y ∈ M, ∀ i, IsIntegral ℤ (algebraMap k L b * X.co (algebraMap k L ∘ y) i)
  int : ∀ y ∈ M, algebraMap k L b • X.τ (algebraMap k L ∘ y) ∈ intMat L (nn S)
  back : ∀ z, X.τ z ∈ intMat L (nn S) → algebraMap k L b • z ∈ exL L M
  gen : ∀ p q, bk S p = bk S q → algebraMap k L b • Matrix.single p q (1 : L) ∈
    Algebra.adjoin (𝓞 L) ((fun y => X.τ (algebraMap k L ∘ y)) '' (M : Set (Vec D k)))
  /-- An operator over an extension acting on `τ` through a map preserving `M` conjugates the
  matrix units inside blocks to matrices over `L` with denominator dividing `b`. -/
  ctl : ∀ {F : Type} [Field F] [Algebra L F] (u : (Mat (nn S) F)ˣ) (g : Mat D k),
    (∀ y ∈ M, g *ᵥ y ∈ M) →
    (∀ y, cju u ((X.τ y).map (algebraMap L F)) =
      (X.τ (g.map (algebraMap k L) *ᵥ y)).map (algebraMap L F)) →
    ∀ p q, bk S p = bk S q → ∃ A : Mat (nn S) L, cju u (Matrix.single p q 1) =
      A.map (algebraMap L F) ∧ algebraMap k L b • A ∈ intMat L (nn S)

theorem stab_exL {M : Submodule (𝓞 k) (Vec D k)} {g : Mat D k} (hg : ∀ y ∈ M, g *ᵥ y ∈ M)
    {y : Vec D L} (hy : y ∈ exL L M) : g.map (algebraMap k L) *ᵥ y ∈ exL L M := by
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨x, hx, rfl⟩ := h; rw [map_mulVec']; exact mem_exL (hg x hx)
  | zero => rw [mulVec_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [mulVec_add]; exact add_mem h h'
  | smul a x _ h =>
    rw [← algebraMap_smul L a x, mulVec_smul, algebraMap_smul]; exact Submodule.smul_mem _ a h

theorem Can.Cmp.fit {X : Can R} {M : Submodule (𝓞 k) (Vec D k)} {b : 𝓞 k}
    (h : X.Cmp (exL L M) (algebraMap k L b)) : Fit X M b where
  fwd i := by obtain ⟨a, rfl⟩ := (ixOf S R.card_eq).surjective i; exact h.fwd a
  bwd y hy := h.bwd _ (mem_exL hy)
  int y hy := h.int _ (mem_exL hy)
  back := h.back
  gen p q hpq := by
    refine Algebra.adjoin_le ?_ (h.gen p q hpq)
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨x, hx, rfl⟩ := h; exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul a x _ h =>
      rw [← algebraMap_smul L a x, map_smul, algebraMap_smul]; exact Subalgebra.smul_mem _ h a
  ctl u g hg hu := h.ctl u fun y hy => ⟨_, stab_exL hg hy, hu y⟩

end Fit

/-! ### The modulus over a Galois splitting field -/

/-- The exponent of the modulus. -/
def gE (S : RSys) (n d e : ℕ) : ℕ := eA (fx S).2 * ((fx S).1 + n * (d * kE n e))

section Gen
variable {D n d e : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] [IsGalois k L] {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k}
  (G : GTor hc L g)

theorem exists_fit (hD0 : 0 < D) (hD : D ≤ n) (hd : finrank k L ≤ d) {u : (k →+* ℂ) → ℝ}
    (hu : ∀ σ, 1 ≤ u σ) (hτ : ∀ σ : k →+* ℂ, ∃ τ : L →+* ℂ, τ.comp (algebraMap k L) = σ)
    (hl : ∀ i, Bd (id : (L →+* ℂ) → _) (fun τ => u (τ.comp (algebraMap k L))) 1 (G.lam i))
    {M : Submodule (𝓞 k) (Vec D k)} (hM : LieL (c.map (algebraMap k L)) (exL L M))
    {ι : Type} {v : ι → Vec D k} (hv : Submodule.span k (Set.range v) = ⊤)
    (hst : ∀ a (l : ℕ), g ^ l *ᵥ v a ∈ M)
    (hk : ∀ a b (l : ℕ), l < n → Bd id u e (killing c (g ^ l *ᵥ v a) (v b))) :
    ∃ (z : Fin G.S.r → Lˣ) (b : 𝓞 k), b ≠ 0 ∧ Bd id u (gE G.S n d e) (b : k) ∧
      Fit ((can G.C).twist z) M b := by
  have hr := G.R.r_pos hD0
  have hcard := G.R.card_eq
  obtain ⟨E, Fv, hE, hF, hE', hF', h0, hb⟩ := exists_pairs G.R G.ss G.reg (n := n) (e := e)
    (fun τ => hu _) (by omega) hl (span_up hv)
    (fun a l => by rw [← pow_map G, map_mulVec']; exact mem_exL (hst a l))
    (fun a b l hl => by rw [← pow_map G, map_mulVec', kil_map]; exact bd_up (hk a b l hl))
  have hn := fun j => rnm_spec hu hτ (h0 j) (hb j)
  have hf := (can G.C).vld.fx
  let w : Fin G.S.r → 𝓞 k := fun j => rnm k (killing (c.map (algebraMap k L)) (E j) (Fv j))
  let m : 𝓞 k := (fx G.S).1 * ∏ j, w j
  have hm0 : m ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hf.pos.ne')
    (prod_ne_zero_iff.2 fun j _ => (hn j).1)
  have hm : (m : k) = (fx G.S).1 * ∏ j, (w j : k) := by
    change algebraMap (𝓞 k) k m = _
    simp only [m, map_mul, map_natCast, map_prod]
  let μ : Md L := ⟨algebraMap k L m, m.isIntegral_coe.algebraMap⟩
  have hμ : μ.val = (fx G.S).1 * ∏ j, algebraMap k L (w j) := by
    change algebraMap k L m = _
    rw [hm, map_mul, map_natCast, map_prod]
  have hdv : ∀ {a : 𝓞 k}, a ∣ m → Dv (algebraMap k L a) μ.val := fun ⟨t, ht⟩ =>
    ⟨algebraMap k L t, t.isIntegral_coe.algebraMap, by
      change algebraMap k L m = _
      rw [ht, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul]⟩
  obtain ⟨z, hz⟩ := (can G.C).exists_twist (M := μ) hM hE hF hE' hF'
    ((map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 hm0))
    (by simpa using hdv (a := (fx G.S).1) (dvd_mul_right _ _))
    fun j => (hn j).2.1.trans (hdv ((dvd_prod_of_mem w (mem_univ j)).mul_left _))
  refine ⟨z, m ^ eA (fx G.S).2, pow_ne_zero _ hm0, ?_, Can.Cmp.fit ?_⟩
  · have h1 : Bd id u ((fx G.S).1 + n * (d * kE n e)) (m : k) := by
      rw [hm]
      refine (Bd.natCast hu le_rfl).mul ((bd_prod hu univ fun j => (hn j).2.2).mono hu ?_)
      rw [card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hd)
    simpa [gE] using h1.pow (eA (fx G.S).2)
  · simpa using hz

end Gen


/-! ### The Lie lattice -/

/-- The exponent of the Killing pairings of translates of the seed. -/
def oE (n B : ℕ) : ℕ := seedE n B + seedE n B + (4 * n + 5) + n + n

/-- A twist of the canonical model of `G` compatible with `lieLat r` up to a modulus of
logarithmic norm at most `E`. -/
def HasFit {A : Amb} {P : Arith A} {r : Rat P} {γ : P.Γ} (G : TorOf r γ) (E : ℝ) : Prop :=
  ∃ (z : Fin G.S.r → (SF (r.σ γ))ˣ) (b : 𝓞 P.k), b ≠ 0 ∧ log (Algebra.norm ℤ b).natAbs ≤ E ∧
    Fit ((can G.C).twist z) (lieLat r) b

section Conc
variable {A : Amb} {P : Arith A} {r : Rat P}

theorem displ_conj' {δ γ : P.Γ} {x : A.G} {R R' : ℝ} (hδ : displ (δ : A.G) x ≤ R')
    (hγ : displ (γ : A.G) x ≤ R) (i : ℕ) :
    displ ((δ * γ ^ i * δ⁻¹ : P.Γ) : A.G) x ≤ R' + i * R + R' :=
  displ_mul2 (displ_mul2 hδ (displ_pow_le hγ i)) (displ_inv'.trans_le hδ)

/-- The Killing pairing of two short translates of the seed. -/
theorem bd_kil {B m : ℕ} (Q : OrbitGeom.Compl P.pr) {γ : P.Γ} {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : displ (γ : A.G) x ≤ R) {x₀ : Vec P.D P.k} {d : Fin m → P.k} (hm : m ≤ A.n)
    (hd : ∀ i, Bd id (un P R) (seedE A.n B) (d i))
    (e : ad P.ck x₀ = ∑ i : Fin m, d i • r.σ (γ ^ (i : ℕ))) {δ δ' : P.Γ} {l : ℕ} (hl : l < A.n)
    (hδ : displ (δ : A.G) x ≤ l * R + R) (hδ' : displ (δ' : A.G) x ≤ R) :
    Bd id (un P R) (oE A.n B) (killing P.ck (r.σ δ *ᵥ x₀) (r.σ δ' *ᵥ x₀)) := by
  have hu := one_le_un (P := P) hR
  have had : ∀ δ : P.Γ, ad P.ck (r.σ δ *ᵥ x₀) =
      ∑ i : Fin m, d i • r.σ (δ * γ ^ (i : ℕ) * δ⁻¹) := fun δ => by
    simp only [ad_rat, e, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, map_mul]
  have hm' : Fintype.card (Fin m) ≤ A.n := by simpa using hm
  change Bd _ _ _ (ad P.ck _ * ad P.ck _).trace
  rw [had, had, sum_mul, trace_sum]
  refine Bd.sum hu hm' fun i => ?_
  rw [mul_sum, trace_sum]
  refine Bd.sum hu hm' fun i' => ?_
  rw [smul_mul_smul_comm, trace_smul, smul_eq_mul, ← map_mul]
  refine ((hd i).mul (hd i')).mul (bd_tr Q r hR (j := 4 * A.n + 4) le_rfl
    ((displ_mul2 (displ_conj' hδ hx i) (displ_conj' hδ' hx i')).trans ?_))
  have h1 : 2 * (l : ℝ) + i + i' ≤ 4 * A.n := by
    exact_mod_cast (by have := i.2; have := i'.2; omega : 2 * l + i + i' ≤ 4 * A.n)
  have := mul_le_mul_of_nonneg_right h1 hR
  push_cast; linarith

theorem hasFit_of_tor {N B C : ℕ} (hN : 0 < N) (hU : LevelTheory.Loc.Unif A.n N B) {γ : P.Γ}
    (G : TorOf r γ) (hC : gE G.S A.n A.n.factorial (oE A.n B) ≤ C) {R : ℝ} (hR : 0 ≤ R)
    {x : A.G} (hx : displ (γ : A.G) x ≤ R) (hs : r.Seen R x) :
    HasFit G (C * (A.n + 1) * (R + P.deg)) := by
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  obtain ⟨x₀, m, d, h0, hm, hd, e⟩ := exists_seed hN hU Q G hR hx
  obtain ⟨_, t, ht, htx⟩ := hs
  have hu := one_le_un (P := P) hR
  have hx₀ : x₀ ∈ lieLat r := by
    rw [mem_lieLat, e]; exact sum_smul_mem _ (fun i => (hd i).1) fun i => mem_repLat _ _
  let w : Fin P.D × Fin P.D → P.Γ := fun i => t (.inl i)
  have hw : ∀ i, displ (w i : A.G) x ≤ R := fun i => htx _
  have hlam := bd_lam G (τ := id) (u := fun τ => un P R (τ.comp (algebraMap P.k _)))
    (M := exp A.n) (isIntegral_trans _
    (isIntegral_of_preserves r.isLattice.1 r.isLattice.2 (r.stable γ))) fun τ j => by
    have h1 := OrbitGeom.tr_le_of Q r (g := γ ^ j) (displ_pow_le hx j) (τ.comp (algebraMap P.k _))
    rw [map_pow] at h1
    rw [← exp_nat_mul, ← exp_add]
    refine h1.trans (exp_le_exp.2 ((trProf_mul_le R j _).trans ?_))
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    unfold un; linarith
  obtain ⟨z, b, hb0, hb, hfit⟩ := exists_fit G P.simple.1 (GapTheory.dim_le_n P) (finrank_SF_le G)
    hu (exists_ext_SF _) hlam (lieL_exL (fun _ h _ h' => br_mem_lieLat h h')
      fun _ h _ h' => int_tr h h') (span_orbit ht.1 h0)
    (fun a l => by rw [← map_pow]; exact rat_mem_lieLat _ (rat_mem_lieLat (w a) hx₀))
    fun a a' l hl => by
      change Bd _ _ _ (killing P.ck (r.σ γ ^ l *ᵥ r.σ (w a) *ᵥ x₀) (r.σ (w a') *ᵥ x₀))
      rw [mulVec_mulVec, ← map_pow, ← map_mul]
      exact bd_kil Q hR hx hm hd e hl (displ_mul2 (displ_pow_le hx l) (hw a)) (hw a')
  exact ⟨z, b, hb0, logN_le hR hb0 (hb.mono hu hC), hfit⟩

end Conc

/-- A twist of the canonical model compatible with `lieLat r` up to a
modulus of controlled size. -/
theorem coreModel (A : Amb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (γ : P.Γ)
    (G : TorOf r γ) (R : ℝ) (x : A.G), 0 ≤ R → A.disp γ x ≤ R → r.Seen R x →
      HasFit G (C * (R + P.deg)) := by
  obtain ⟨N, B, hN, hU⟩ := LevelTheory.Loc.exists_unif A.n
  obtain ⟨C, hC⟩ := exists_boundS A.n fun S => gE S A.n A.n.factorial (oE A.n B)
  exact ⟨C * (A.n + 1), by positivity, fun P _ _ G _ _ hR hx hs =>
    hasFit_of_tor hN hU G (hC _ (G.R.card_eq.trans_le (GapTheory.dim_le_n P)) (sm_rsysOf G.C.b))
      hR hx hs⟩

end

end WeightModel.HW
