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

public import ThinPart.LieArith.SplitC
public import ThinPart.LieArith.IntTrace

@[expose] public section

set_option linter.all false

/-!
# Integrality and size of the regularity test

The eigenvalues of `ad (lproj c g)` for a strongly regular automorphism `g` are rational
combinations of the eigenvalues of `g` with denominator and coefficients bounded in terms of
the dimension. Hence a fixed multiple of `regTest` is an algebraic integer of controlled size.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix ThinPart Module Polynomial
open LieArith (hgram hank map_hgram regTest regTest_map lproj SBr RSys RFr DBas autGroup sbrAt
  SplitC monoM)

noncomputable section

/-! ### Uniform pseudo-inverses -/

section PInv
variable {m r : ℕ}

/-- The Gram matrix of the columns. -/
def gramZ (M : Matrix (Fin m) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ := Mᵀ * M

/-- The adjugate pseudo-inverse. -/
def pinvZ (M : Matrix (Fin m) (Fin r) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  M * (gramZ M).adjugate * Mᵀ

theorem det_gramZ_ne {M : Matrix (Fin m) (Fin r) ℤ} (h : Function.Injective M.mulVec) :
    (gramZ M).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine hv (h ?_)
  rw [mulVec_zero]
  have : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← gramZ, e, zero_dotProduct]
  exact dotProduct_self_eq_zero.1 this

/-- Integer matrices over a ring. -/
abbrev zc {a b : Type} (K : Type) [CommRing K] (M : Matrix a b ℤ) : Matrix a b K :=
  M.map (Int.castRingHom K)

theorem zc_mul {a b d : Type} [Fintype b] (K : Type) [CommRing K] (M : Matrix a b ℤ)
    (N : Matrix b d ℤ) : zc K (M * N) = zc K M * zc K N := Matrix.map_mul

theorem zc_smul {a b : Type} (K : Type) [CommRing K] (s : ℤ) (M : Matrix a b ℤ) :
    zc K (s • M) = (s : K) • zc K M := by
  ext i j; exact Int.cast_mul s (M i j)

theorem zc_smul_one {a : Type} [DecidableEq a] (K : Type) [CommRing K] (s : ℤ) :
    zc K (s • (1 : Matrix a a ℤ)) = (s : K) • (1 : Matrix a a K) := by
  rw [zc_smul]; congr 1; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem pinvZ_spec {K : Type} [Field K] (M : Matrix (Fin m) (Fin r) ℤ) (u : Fin r → K)
    (l : Fin m → K) (h : zc K Mᵀ *ᵥ (zc K M *ᵥ u) = zc K Mᵀ *ᵥ l) :
    ((gramZ M).det : K) • (zc K M *ᵥ u) = zc K (pinvZ M) *ᵥ l := by
  rw [pinvZ, zc_mul, zc_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← h, ← mulVec_smul]
  congr 1
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← zc_mul, ← zc_mul, ← gramZ, adjugate_mul]
  rw [zc_smul_one, smul_mulVec, one_mulVec]

/-- Codes for integer matrices with entries in `[-4, 4]`. -/
abbrev Code (D : ℕ) := Σ s : Fin (D + 1) × Fin (D + 1), Fin s.1 → Fin s.2 → Fin 9

def Code.mat {D : ℕ} (x : Code D) : Matrix (Fin x.1.1) (Fin x.1.2) ℤ :=
  Matrix.of fun i j => ((x.2 i j : ℕ) : ℤ) - 4

def Code.den {D : ℕ} (x : Code D) : ℕ := max 1 (gramZ x.mat).det.natAbs

def Code.size {D : ℕ} (x : Code D) : ℕ :=
  univ.sup fun p : Fin x.1.1 × Fin x.1.1 => (pinvZ x.mat p.1 p.2).natAbs

theorem exists_unif_aux {D : ℕ} (x : Code D) (hx : (gramZ x.mat).det ≠ 0) :
    ∃ Q : Matrix (Fin x.1.1) (Fin x.1.1) ℤ,
      (∀ i j, |Q i j| ≤ ((∏ y : Code D, y.den) * univ.sup (Code.size (D := D)) : ℕ)) ∧
      ∀ (K : Type) [Field K] (u : Fin x.1.2 → K) (l : Fin x.1.1 → K),
        zc K x.matᵀ *ᵥ (zc K x.mat *ᵥ u) = zc K x.matᵀ *ᵥ l →
        ((∏ y : Code D, y.den : ℕ) : K) • (zc K x.mat *ᵥ u) = zc K Q *ᵥ l := by
  obtain ⟨q, hq⟩ := dvd_prod_of_mem Code.den (mem_univ x)
  have hden : (x.den : ℤ) = |(gramZ x.mat).det| := by
    rw [Code.den, max_eq_right (Int.natAbs_pos.2 hx), Int.natCast_natAbs]
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℤ, s * (gramZ x.mat).det = (∏ y : Code D, y.den : ℕ) ∧
      |s| ≤ (∏ y : Code D, y.den : ℕ) := by
    refine ⟨(gramZ x.mat).det.sign * q, ?_, ?_⟩
    · rw [hq, Nat.cast_mul, hden, mul_right_comm, Int.sign_mul_self, Int.natCast_natAbs]
    · rw [abs_mul, Int.abs_sign_of_ne_zero hx, one_mul, hq, Nat.abs_cast]
      exact_mod_cast Nat.le_mul_of_pos_left _ (by unfold Code.den; omega)
  refine ⟨s • pinvZ x.mat, fun i j => ?_, fun K _ u l h => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.cast_mul]
    refine mul_le_mul hs1 ?_ (abs_nonneg _) (by positivity)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_sup (f := fun p : Fin x.1.1 × Fin x.1.1 =>
      (pinvZ x.mat p.1 p.2).natAbs) (mem_univ (i, j))).trans
      (le_sup (f := Code.size (D := D)) (mem_univ x))
  · rw [zc_smul, smul_mulVec, ← pinvZ_spec _ u l h, smul_smul, ← Int.cast_mul, hs, Int.cast_natCast]

/-- Uniform pseudo-inverses for matrices of size at most `D` with entries in `[-4, 4]`. -/
theorem exists_unif (D : ℕ) : ∃ N B : ℕ, 0 < N ∧ ∀ {m r : ℕ}, m ≤ D → r ≤ D →
    ∀ M : Matrix (Fin m) (Fin r) ℤ, (∀ i j, |M i j| ≤ 4) → (gramZ M).det ≠ 0 →
    ∃ Q : Matrix (Fin m) (Fin m) ℤ, (∀ i j, |Q i j| ≤ B) ∧
      ∀ (K : Type) [Field K] (u : Fin r → K) (l : Fin m → K),
        zc K Mᵀ *ᵥ (zc K M *ᵥ u) = zc K Mᵀ *ᵥ l → (N : K) • (zc K M *ᵥ u) = zc K Q *ᵥ l := by
  refine ⟨∏ y : Code D, y.den, (∏ y : Code D, y.den) * univ.sup (Code.size (D := D)), prod_pos fun y _ => lt_max_of_lt_left one_pos, fun {m r} hm hr M hM h0 => ?_⟩
  let x : Code D := ⟨(⟨m, by omega⟩, ⟨r, by omega⟩), fun i j => ⟨(M i j + 4).toNat, by
    have := abs_le.1 (hM i j); omega⟩⟩
  have e : x.mat = M := by
    ext i j
    have := abs_le.1 (hM i j)
    change (((M i j + 4).toNat : ℕ) : ℤ) - 4 = _
    omega
  have := exists_unif_aux x
  rw [e] at this
  exact this h0

end PInv

/-! ### The spectrum of the projection -/

section Spec

theorem pairing_bound {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (i : Fin (LieArith.rsysOf b).m)
    (j : Fin (LieArith.rsysOf b).r) :
    |((LieArith.rsysOf b).A * (LieArith.rsysOf b).C) i j| ≤ 4 := by
  set a := (LieArith.rIx b).symm i
  set l := (LieArith.sIx b).symm j
  have e : ((LieArith.rsysOf b).A * (LieArith.rsysOf b).C) i j = P.pairingIn ℤ a l := by
    apply Int.cast_injective (α := K)
    have h1 : ((P.pairingIn ℤ a l : ℤ) : K) = P.pairing a l := P.algebraMap_pairingIn ℤ a l
    rw [h1, LieArith.pairing_rco b, Matrix.mul_apply, Int.cast_sum,
      ← Equiv.sum_comp (LieArith.sIx b).symm]
    refine sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul]
    congr 1
    exact b.algebraMap_cartanMatrixIn_apply ℤ _ _
  rw [e]
  have := P.pairingIn_pairingIn_mem_set_of_isCrystallographic a l
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
  rw [abs_le]; omega

theorem det_gram_ne (S : RSys) : (gramZ (S.A * S.C)).det ≠ 0 :=
  det_gramZ_ne fun v w h => S.C_inj (S.ev_inj (R := ℤ) (by
    rwa [RSys.ev_int, RSys.ev_int, mulVec_mulVec, mulVec_mulVec]))

theorem ev_cor_s {K : Type} [CommRing K] (S : RSys) (i : Fin S.m) (j : Fin S.r) :
    S.ev (fun l => (S.cor (S.s j) l : K)) i = ((S.A * S.C) i j : K) := by
  simp [RSys.ev_apply, Matrix.mul_apply, S.cor_s]

/-- The data of the spectra of `g` and of its projection. -/
structure Spec {D : ℕ} {K : Type} [Field K] (c : Bracket D K) (g : Mat D K) (N B : ℕ) where
  ι : Type
  [fin : Fintype ι]
  card : Fintype.card ι = D
  lam : ι → K
  mu : ι → K
  tr_lam : ∀ k, (g ^ k).trace = ∑ a, lam a ^ k
  tr_mu : ∀ k, (ad c (lproj c g) ^ k).trace = ∑ a, mu a ^ k
  eig : ∀ a, ∃ v : Vec D K, v ≠ 0 ∧ g *ᵥ v = lam a • v
  comb : ∀ a, ∃ q : ι → ℤ, (∀ b, |q b| ≤ B) ∧ (N : K) * mu a = ∑ b, (q b : K) * lam b

attribute [instance] Spec.fin

/-- The conclusion of `exists_unif`. -/
def Unif (D N B : ℕ) : Prop := ∀ {m r : ℕ}, m ≤ D → r ≤ D →
    ∀ M : Matrix (Fin m) (Fin r) ℤ, (∀ i j, |M i j| ≤ 4) → (gramZ M).det ≠ 0 →
    ∃ Q : Matrix (Fin m) (Fin m) ℤ, (∀ i j, |Q i j| ≤ B) ∧
      ∀ (K : Type) [Field K] (u : Fin r → K) (l : Fin m → K),
        zc K Mᵀ *ᵥ (zc K M *ᵥ u) = zc K Mᵀ *ᵥ l → (N : K) • (zc K M *ᵥ u) = zc K Q *ᵥ l

theorem solve_frame {D N B : ℕ} (hU : Unif D N B) {K : Type} [Field K] [CharZero K] (S : RSys)
    (hcard : S.r + S.m = D) (hbd : ∀ i j, |(S.A * S.C) i j| ≤ 4) (t : Fin S.r → K)
    (lam : Fin S.m → K)
    (hrel : ∀ j, ∑ i, (((S.A * S.C) i j : ℤ) : K) * S.ev t i =
      ∑ i, (((S.A * S.C) i j : ℤ) : K) * lam i) :
    ∃ Q : Matrix (Fin S.m) (Fin S.m) ℤ, (∀ i j, |Q i j| ≤ B) ∧
      ∀ i, (N : K) * S.ev t i = ∑ j, (Q i j : K) * lam j := by
  obtain ⟨Q, hQ, hQs⟩ := hU (by omega) (by omega) _ hbd (det_gram_ne S)
  refine ⟨Q, hQ, fun i => ?_⟩
  let u : Fin S.r → K := zc K S.C.adjugate *ᵥ t
  have hu : zc K (S.A * S.C) *ᵥ u = (S.C.det : K) • S.ev t := by
    simp only [u]
    rw [zc_mul, ← mulVec_mulVec, mulVec_mulVec t, ← zc_mul, mul_adjugate, zc_smul_one, smul_mulVec,
      one_mulVec, mulVec_smul]; rfl
  have := hQs K u ((S.C.det : K) • lam) (by
    rw [hu, mulVec_smul, mulVec_smul]; congr 1; exact funext hrel)
  rw [hu, mulVec_smul, smul_comm] at this
  exact congrFun (smul_right_injective _ (Int.cast_ne_zero.2 S.det) this) i

theorem spec_of_frame {D N B : ℕ} (hU : Unif D N B) {K : Type} [Field K] [CharZero K]
    {c : Bracket D K} (hc : IsSemisimple c) {S : RSys} (R : RFr S c)
    (hbd : ∀ i j, |(S.A * S.C) i j| ≤ 4) {w : Fin S.r → Kˣ} (hw : RFr.SReg (S := S) w) :
    Nonempty (Spec c (R.T w) N B) := by
  obtain ⟨t, hxt⟩ : ∃ t, lproj c (R.T w) = R.cart t :=
    ⟨_, R.eq_cart_of_fix hw (LieArith.lproj_fix hc (R.T_mem hc w))⟩
  obtain ⟨Q, hQ, hfin⟩ := solve_frame hU S R.card_eq hbd t
    (fun i => ((LieArith.mono w (S.A i) : Kˣ) : K)) fun j => by
    have := Ad.kil_proj hc (R.T w) (R.cart fun l => (S.cor (S.s j) l : K))
    change killing c (lproj c _) _ = _ at this
    rw [hxt, killing, R.ad_cart, R.ad_cart, RFr.coe_T, R.dg_mul, R.dg_mul, R.trace_dg,
      R.trace_dg, Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Pi.mul_apply, RSys.evI, mul_zero, sum_const_zero, zero_add, ev_cor_s,
      RFr.tor_inr] at this
    rw [sum_congr rfl fun i _ => mul_comm _ _, this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨⟨S.Ix, by simp [R.card_eq], fun a => ((RFr.tor w a : Kˣ) : K), S.evI t,
    fun k => by rw [RFr.coe_T, R.dg_pow, R.trace_dg]; rfl,
    fun k => by rw [hxt, R.ad_cart, R.dg_pow, R.trace_dg]; rfl,
    fun a => ⟨R.v a, fun h => by simpa using congrArg (R.co a) h, R.dg_v _ _⟩, fun a => ?_⟩⟩
  rcases a with j | i
  · exact ⟨0, fun _ => by simp, by simp [RSys.evI]⟩
  · refine ⟨Sum.elim 0 (Q i), fun b => ?_, ?_⟩
    · rcases b with b | b
      exacts [by simp, hQ i b]
    · simpa [RSys.evI, Fintype.sum_sum_type] using hfin i

theorem exists_spec (D : ℕ) : ∃ N B : ℕ, 0 < N ∧ ∀ {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] {c : Bracket D K} (hc : IsSemisimple c), 0 < D → ∀ {g : (Mat D K)ˣ},
    g ∈ autGroup c → regTest c (SBr.nr ⟨c, hc⟩) g ≠ 0 → Nonempty (Spec c g N B) := by
  obtain ⟨N, B, hN, hU⟩ := exists_unif D
  refine ⟨N, B, hN, fun {K} _ _ _ {c} hc hD {g} hg ht => ?_⟩
  obtain ⟨C, w, -, -, hw, rfl⟩ := LieArith.exists_splitC (hc := hc) (f := RingHom.id K) hD hg ht
    fun l _ => ⟨l, rfl⟩
  exact spec_of_frame hU hc C.R (pairing_bound C.b) hw

end Spec

/-! ### The scaled test -/

/-- The degree of homogeneity of the Hankel determinant of size `k`. -/
def hdeg (k : ℕ) : ℕ := 2 * ∑ i : Fin k, (i : ℕ)

/-- The regularity test cleared of denominators. -/
def sTest {D : ℕ} {K : Type} [Field K] (N : ℕ) (c : Bracket D K) (m : ℕ) (g : Mat D K) : K :=
  hgram (m + 1) ((N : K) • ad c (lproj c g)) * hgram (m + 1) g

theorem sTest_eq {D : ℕ} {K : Type} [Field K] (N : ℕ) (c : Bracket D K) (m : ℕ) (g : Mat D K) :
    sTest N c m g = (N : K) ^ hdeg (m + 1) * regTest c m g := by
  rw [sTest, LieArith.hgram_smul, regTest, mul_assoc]; rfl

theorem sTest_ne {D : ℕ} {K : Type} [Field K] [CharZero K] {N : ℕ} (hN : 0 < N)
    (c : Bracket D K) (m : ℕ) (g : Mat D K) : sTest N c m g ≠ 0 ↔ regTest c m g ≠ 0 := by
  rw [sTest_eq]; simp [hN.ne']

theorem sTest_map {D : ℕ} {K K' : Type} [Field K] [Field K'] {c : Bracket D K}
    (hc : IsSemisimple c) (f : K →+* K') (N m : ℕ) (g : Mat D K) :
    sTest N (c.map f) m (g.map f) = f (sTest N c m g) := by
  rw [sTest_eq, sTest_eq, map_mul, map_pow, map_natCast, regTest_map hc]

section Spec2
variable {D N B : ℕ} {K : Type} [Field K] {c : Bracket D K} {g : Mat D K} (P : Spec c g N B)

theorem Spec.sTest_eq (m : ℕ) : sTest N c m g =
    hank (m + 1) (fun k => ∑ a, ((N : K) * P.mu a) ^ k) * hank (m + 1) fun k => ∑ a, P.lam a ^ k := by
  simp only [sTest, hgram, _root_.smul_pow, trace_smul, P.tr_lam, P.tr_mu, smul_eq_mul, mul_sum,
    mul_pow]

theorem isIntegral_of_eig {p : ℤ[X]} (hp : p.Monic) (h0 : aeval g p = 0) {v : Vec D K} {l : K}
    (hv : v ≠ 0) (hl : g *ᵥ v = l • v) : IsIntegral ℤ l := by
  have hpow : ∀ n : ℕ, g ^ n *ᵥ v = l ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hl, mulVec_smul, ih, smul_smul, pow_succ']
  have : aeval g p *ᵥ v = aeval l p • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_mulVec, Finset.sum_smul]
    exact sum_congr rfl fun n _ => by rw [smul_mulVec, hpow, smul_assoc]
  rw [h0, zero_mulVec] at this
  exact ⟨p, hp, (smul_eq_zero.1 this.symm).resolve_right hv⟩

theorem isIntegral_hank {ι : Type} [Fintype ι] {v : ι → K} (hv : ∀ a, IsIntegral ℤ (v a))
    (k : ℕ) : IsIntegral ℤ (hank k fun n => ∑ a, v a ^ n) :=
  IsIntegral.det fun i j => IsIntegral.sum _ fun a _ => (hv a).pow _

theorem Spec.isIntegral (P : Spec c g N B) (hg : IsIntegral ℤ g) (m : ℕ) : IsIntegral ℤ (sTest N c m g) := by
  obtain ⟨p, hp, h0⟩ := hg
  have h1 : ∀ a, IsIntegral ℤ (P.lam a) := fun a => by
    obtain ⟨v, hv, hl⟩ := P.eig a
    exact isIntegral_of_eig hp h0 hv hl
  rw [P.sTest_eq]
  refine (isIntegral_hank (fun a => ?_) _).mul (isIntegral_hank h1 _)
  obtain ⟨q, -, e⟩ := P.comb a
  rw [e]
  exact IsIntegral.sum _ fun b _ => (isIntegral_algebraMap (x := q b)).mul (h1 b)

end Spec2

/-! ### Size -/

/-- Eigenvalues are bounded by the growth of the power sums. -/
theorem norm_le_of_psum {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (hb : 0 < b)
    {M : ℝ} (h : ∀ k, ‖∑ a, v a ^ k‖ ≤ M * b ^ k) (a₀ : ι) : ‖v a₀‖ ≤ b := by
  classical
  set S := univ.image v
  set x := v a₀
  let q : ℂ[X] := ∏ y ∈ S.erase x, (X - C y)
  have hq : q.eval x ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro y hy
    simpa [sub_eq_zero] using (ne_of_mem_erase hy).symm
  have hq0 : ∀ a, v a ≠ x → q.eval (v a) = 0 := fun a ha => by
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨ha, mem_image_of_mem v (mem_univ a)⟩) (by simp)
  set w : ℕ := (univ.filter fun a => v a = x).card
  have hw : 0 < w := card_pos.2 ⟨a₀, by simp [x]⟩
  set c₀ : ℝ := ‖(w : ℂ) * q.eval x‖
  have hc₀ : 0 < c₀ := norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 hw.ne') hq)
  set c₁ : ℝ := ∑ j ∈ range (q.natDegree + 1), ‖q.coeff j‖ * (M * b ^ j)
  have key : ∀ k, c₀ * ‖x‖ ^ k ≤ c₁ * b ^ k := fun k => by
    have e : ∑ j ∈ range (q.natDegree + 1), q.coeff j * ∑ a, v a ^ (k + j) =
        (w : ℂ) * q.eval x * x ^ k := by
      simp only [mul_sum]
      rw [sum_comm]
      have : ∀ a, ∑ j ∈ range (q.natDegree + 1), q.coeff j * v a ^ (k + j) =
          if v a = x then q.eval x * x ^ k else 0 := fun a => by
        have : ∑ j ∈ range (q.natDegree + 1), q.coeff j * v a ^ (k + j) =
            q.eval (v a) * v a ^ k := by
          rw [eval_eq_sum_range, sum_mul]
          exact sum_congr rfl fun j _ => by ring
        rw [this]; split_ifs with e
        · rw [e]
        · rw [hq0 a e, zero_mul]
      simp only [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_assoc, w]
    rw [← norm_pow, ← norm_mul, ← e, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, mul_assoc, mul_assoc, ← pow_add, add_comm j]
    gcongr; exact h _
  by_contra! hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c₁ / c₀) ((one_lt_div hb).2 hlt)
  rw [div_pow, div_lt_div_iff₀ hc₀ (by positivity)] at hk
  linarith [key k]

theorem norm_det_le' {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} {b : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ b) : ‖A.det‖ ≤ k.factorial * b ^ k := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin k), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤
        ∑ _σ : Equiv.Perm (Fin k), b ^ k := sum_le_sum fun σ _ => by
        rw [norm_units_zsmul, norm_prod]
        exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _).trans (by simp)
    _ = _ := by simp [Fintype.card_perm]

theorem norm_hank_le {ι : Type} [Fintype ι] {D k : ℕ} (hD : Fintype.card ι ≤ D) (hk : k ≤ D + 1)
    {v : ι → ℂ} {b : ℝ} (hb : 1 ≤ b) (hv : ∀ a, ‖v a‖ ≤ b) :
    ‖hank k fun n => ∑ a, v a ^ n‖ ≤ (D + 1).factorial * ((D + 1) * b ^ (2 * (D + 1))) ^ (D + 1) := by
  have hb0 : 0 ≤ b := by linarith
  have h1 : 1 ≤ ((D : ℝ) + 1) * b ^ (2 * (D + 1)) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hb)
  refine (norm_det_le' (b := ((D : ℝ) + 1) * b ^ (2 * (D + 1))) fun i j => ?_).trans ?_
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b ^ (2 * (D + 1)))
      fun a _ => ?_).trans ?_)
    · rw [norm_pow]
      have := i.2; have := j.2
      exact (pow_le_pow_left₀ (norm_nonneg _) (hv a) _).trans
        (pow_le_pow_right₀ hb (by omega))
    · rw [sum_const, card_univ, nsmul_eq_mul]
      gcongr
      exact_mod_cast hD.trans (Nat.le_succ D)
  · gcongr

/-- The exponent in the size bound. -/
def sExp (D : ℕ) : ℕ := 2 * ((2 * (D + 1)) * (D + 1))

/-- **Integrality and size of the scaled test.** -/
theorem exists_sTest (D : ℕ) : ∃ (N : ℕ) (C₀ : ℝ), 0 < N ∧ 0 ≤ C₀ ∧
    (∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {c : Bracket D K}
      (hc : IsSemisimple c), 0 < D → ∀ {g : (Mat D K)ˣ}, g ∈ autGroup c →
      regTest c (SBr.nr ⟨c, hc⟩) g ≠ 0 → IsIntegral ℤ (g : Mat D K) →
      IsIntegral ℤ (sTest N c (SBr.nr ⟨c, hc⟩) g)) ∧
    ∀ {c : Bracket D ℂ} (hc : IsSemisimple c), 0 < D → ∀ {g : (Mat D ℂ)ˣ}, g ∈ autGroup c →
      regTest c (SBr.nr ⟨c, hc⟩) g ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ k : ℕ, ‖((g : Mat D ℂ) ^ k).trace‖ ≤ Real.exp (s + k * s)) →
      ‖sTest N c (SBr.nr ⟨c, hc⟩) g‖ ≤ Real.exp (C₀ + sExp D * s) := by
  obtain ⟨N, B, hN, hS⟩ := exists_spec D
  set M : ℝ := (D + 1) * (B + 1)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  set F : ℝ := (D + 1).factorial * ((D + 1) * M ^ (2 * (D + 1))) ^ (D + 1)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos _)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hM)))
  refine ⟨N, 2 * Real.log F, hN, mul_nonneg zero_le_two (Real.log_nonneg hF),
    fun hc hD g hg ht hi => (hS hc hD hg ht).some.isIntegral hi _,
    fun {c} hc hD {g} hg ht s hs htr => ?_⟩
  obtain ⟨P⟩ := hS hc hD hg ht
  set b := Real.exp s
  have hb : 1 ≤ b := Real.one_le_exp hs
  have hl : ∀ a, ‖P.lam a‖ ≤ b := norm_le_of_psum P.lam (M := b) (Real.exp_pos s) fun k => by
    rw [← P.tr_lam, ← Real.exp_nat_mul, ← Real.exp_add]; exact htr k
  have hbM : 1 ≤ M * b := one_le_mul_of_one_le_of_one_le hM hb
  have hmu : ∀ a, ‖(N : ℂ) * P.mu a‖ ≤ M * b := fun a => by
    obtain ⟨q, hq, e⟩ := P.comb a
    rw [e]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (B : ℝ) * b) fun i _ => ?_).trans ?_)
    · rw [norm_mul, Complex.norm_intCast]
      gcongr
      exacts [by exact_mod_cast hq i, hl i]
    · rw [sum_const, card_univ, P.card, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact mul_le_mul (by simp) (by simp) (by positivity) (by positivity)
  have hk : (SBr.nr ⟨c, hc⟩) + 1 ≤ D + 1 := Nat.succ_le_succ (Nat.sub_le _ _)
  rw [P.sTest_eq, norm_mul]
  refine (mul_le_mul (norm_hank_le P.card.le hk hbM hmu)
    (norm_hank_le P.card.le hk hbM fun a => (hl a).trans (le_mul_of_one_le_left (by positivity) hM))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.exp_add, two_mul (Real.log F), Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul]
  simp only [F, b, sExp, mul_pow]
  ring

end

end LevelTheory.Loc
