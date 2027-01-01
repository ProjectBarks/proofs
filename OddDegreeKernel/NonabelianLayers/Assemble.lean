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

public import OddDegreeKernel.NonabelianLayers.Ctx
import all OddDegreeKernel.NonabelianLayers.Ctx

/-! # Assembling windows over a site -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Filter Topology

/-! ## Local lemmas -/

section Local

variable {Z : Setup} {v : Place}

theorem dp2_smul_iff {m n : ℕ} {x : Vc Z v} : Dp2 (m + n) (pp v m • x) ↔ Dp2 n x :=
  forall_congr' fun _ => Dp.pp_mul

theorem dp2_inv_smul_iff {m n : ℕ} {x : Vc Z v} :
    Dp2 n ((pp v m)⁻¹ • x) ↔ Dp2 (m + n) x := by
  rw [← dp2_smul_iff (m := m), smul_smul, mul_inv_cancel₀ (pp_ne m), one_smul]

theorem bb_conj_un (e : ℕ) (x : Vc Z v) :
    (bb Z v e)⁻¹ * un x * bb Z v e = un ((pp v (Z.n * e))⁻¹ • x) := by
  rw [bb_inv_mul_un, inv_mul_cancel_right]

theorem Tor.commute_bb (t : Tor Z v) (e : ℕ) : Commute (Tor.emb v t) (bb Z v e) :=
  isDiag_commute t.isDiag (isDiag_bb e)

/-- Conjugating a torus element by `un x * bb^e`. -/
theorem conj_tor_bb (e : ℕ) (t : Tor Z v) (x : Vc Z v) :
    (un x * bb Z v e)⁻¹ * Tor.emb v t * (un x * bb Z v e) =
      un ((pp v (Z.n * e))⁻¹ • (sc t.r x - x)) * Tor.emb v t := by
  have : (un x * bb Z v e)⁻¹ * Tor.emb v t * (un x * bb Z v e) =
      (bb Z v e)⁻¹ * ((un x)⁻¹ * (Tor.emb v t * un x)) * bb Z v e := by group
  rw [this, t.emb_mul_un, ← mul_assoc (un x)⁻¹, un_neg_add, ← mul_assoc, bb_inv_mul_un,
    mul_assoc, (t.commute_bb e).eq, ← mul_assoc, inv_mul_cancel_right]

theorem conj_un_bb (e : ℕ) (x y : Vc Z v) :
    (un x * bb Z v e)⁻¹ * (un y * bb Z v e) = un ((pp v (Z.n * e))⁻¹ • (y - x)) := by
  rw [← bb_conj_un, ← un_neg_add]; group

theorem tor_mul_un_bb (e : ℕ) (t : Tor Z v) (x : Vc Z v) :
    Tor.emb v t * (un x * bb Z v e) = un (sc t.r x) * bb Z v e * Tor.emb v t := by
  rw [← mul_assoc, t.emb_mul_un, mul_assoc, (t.commute_bb e).eq, mul_assoc]

theorem un_eq_pow {N : ℕ} (hN : ¬ v.prime ∣ N) {x : Vc Z v} (hx : Dp2 0 x) :
    ∃ y, Dp2 0 y ∧ un x = un y ^ N := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  have hinv := inv_natCast_mem_Ov hN
  refine ⟨(N : Kv v)⁻¹ • x, fun i => (hx i).mul_left hinv, ?_⟩
  rw [← un_nsmul, ← Nat.cast_smul_eq_nsmul (Kv v), smul_smul,
    mul_inv_cancel₀ (natCast_ne_zero' v hN0), one_smul]

/-- A normal subgroup of `SL_n(ℚ_v)` containing `K_v` is everything. -/
theorem eq_top_of_normal {N : Subgroup (G3 Z v)} [N.Normal] (h : Cg Z v 0 ≤ N) : N = ⊤ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Ix Z)
  have hi : none ≠ some i := (Option.some_ne_none i).symm
  have h1 : tv hi (1 : Kv v) ∈ N := h (tv_mem_Cg0 hi (one_mem _))
  have h2 := ‹N.Normal›.conj_mem _ h1 (bb Z v 1)⁻¹
  rw [inv_inv, ← un_single, bb_conj_un, ← Pi.single_smul, un_single] at h2
  refine eq_top_of_big_tv h hi (Option.some_ne_none j).symm
    (fun e => hij (Option.some_injective _ e)) (a := (pp v (Z.n * 1))⁻¹ * 1) (fun hc => ?_)
    h2
  rw [mul_one] at hc
  have := Z.five_le
  have h3 : Dp v (Z.n * 1) 1 := Dp.iff.2 ⟨_, hc, (mul_inv_cancel₀ (pp_ne _)).symm⟩
  exact not_dp_one (h3.mono (by omega))

end Local

/-! ## Numerical assembly -/

/-- From windows with `|P| ≤ T n` and `|B| ≤ b ^ T n` to `Windows`. -/
theorem windows_of {Γ : Type} [Group Γ] {good : Set Γ} {p : ℕ} (hp : 2 ≤ p) {q d : ℕ} (hq0 : q ≠ 0)
    (c₀ a n₀ b : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, n₀ ≤ n → ∃ W : Window Γ, Function.Surjective W.q ∧
      Nat.card W.P ≤ c₀ * (p ^ (a + q * n)) ^ d ∧
      Nat.card W.q.ker ≤ b ^ (c₀ * (p ^ (a + q * n)) ^ d) ∧
      W.Catches good (Real.exp (-c * ((p : ℝ) ^ q) ^ n))) : Windows good := by
  set M : ℝ := (c₀ : ℝ) * ((p : ℝ) ^ a) ^ d + 1 with hM
  set L : ℝ := Real.log b + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_natCast_nonneg b]
  have hM1 : 1 ≤ M := by rw [hM]; exact le_add_of_nonneg_left (by positivity)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine ⟨(p : ℝ) ^ q, M * (L + 1), c, d, n₀, one_lt_pow₀ hp1 hq0, by positivity, hc,
    fun n hn => ?_⟩
  obtain ⟨W, hq, hP, hB, hcat⟩ := h n hn
  set R : ℝ := (((p : ℝ) ^ q) ^ n) ^ d
  set T : ℕ := c₀ * (p ^ (a + q * n)) ^ d
  have hR : 1 ≤ R := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hp1.le))
  have hT : (T : ℝ) ≤ M * R := by
    have : (T : ℝ) = (c₀ : ℝ) * ((p : ℝ) ^ a) ^ d * R := by
      simp only [T, R]; push_cast; ring
    rw [this, hM]; nlinarith
  have hP' : (Nat.card W.P : ℝ) ≤ M * R := le_trans (by exact_mod_cast hP) hT
  refine ⟨W, hq, hP'.trans ?_, ?_, hcat⟩
  · have : 0 ≤ M * R := by positivity
    nlinarith
  · have hP0 : (0 : ℝ) < Nat.card W.P := by exact_mod_cast Nat.card_pos
    have hB0 : (0 : ℝ) < Nat.card W.q.ker := by exact_mod_cast Nat.card_pos
    rw [W.card_eq hq, Nat.cast_mul, Real.log_mul hP0.ne' hB0.ne']
    have l1 : Real.log (Nat.card W.P) ≤ M * R :=
      (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
    have l2 : Real.log (Nat.card W.q.ker) ≤ M * R * L := by
      have hB' : (Nat.card W.q.ker : ℝ) ≤ (b : ℝ) ^ T := by exact_mod_cast hB
      refine (Real.log_le_log hB0 hB').trans ?_
      rw [Real.log_pow]
      exact mul_le_mul hT (by rw [hL]; linarith) (Real.log_natCast_nonneg b) (by positivity)
    nlinarith

theorem Window.Catches.mono {Γ : Type} [Group Γ] {W : Window Γ} {good : Set Γ} {ε ε' : ℝ}
    (h : W.Catches good ε) (hle : ε ≤ ε') : W.Catches good ε' := fun t ht =>
  let ⟨s, hs, h'⟩ := h t ht
  ⟨s, hs, h'.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

/-! ## Windows over a site -/

namespace Site

variable {Z : Setup} {W : Ctx Z} (S : Site W)

/-- A window from a continuous finite quotient of `θ⁻¹(K)`. -/
def win {Q : Type} [Group Q] [Finite Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E))
    (hker : ∀ e : W.Δ, (e : W.X.E) ∈ U → f e = 1) (B : Subgroup Q) [B.Normal] :
    Window Z.Gamma := mkWindow W.gam f (W.surj_gam f hf hU hker) B

theorem win_surj {Q : Type} [Group Q] [Finite Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E))
    (hker : ∀ e : W.Δ, (e : W.X.E) ∈ U → f e = 1) (B : Subgroup Q) [B.Normal] :
    Function.Surjective (win f hf hU hker B).q := QuotientGroup.mk'_surjective B

theorem win_ker {Q : Type} [Group Q] [Finite Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E))
    (hker : ∀ e : W.Δ, (e : W.X.E) ∈ U → f e = 1) (B : Subgroup Q) [B.Normal] :
    Nat.card (win f hf hU hker B).q.ker = Nat.card B := by
  change Nat.card (QuotientGroup.mk' B).ker = _
  rw [QuotientGroup.ker_mk']

/-- Lifts of a cover. -/
theorem exists_cover_Δ (n : Lev) : ∃ c₀ : ℕ, ∀ m, ∃ T : Finset W.Δ,
    T.card ≤ c₀ * (S.v.prime ^ m) ^ (Z.n * Z.n) ∧
      ∀ e : W.Δ, ∃ c ∈ T, W.X.θ (c⁻¹ * e : W.Δ) ∈ S.Vk m n := by
  classical
  obtain ⟨c₀, h⟩ := S.exists_cover n
  refine ⟨c₀, fun m => ?_⟩
  obtain ⟨T, hT, h1, h2⟩ := h m
  refine ⟨T.attach.image fun c => W.lift ⟨c.1, h1 _ c.2⟩,
    Finset.card_image_le.trans (by rwa [Finset.card_attach]), fun e => ?_⟩
  obtain ⟨c, hc, hc'⟩ := h2 _ e.2
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨c, hc⟩), ?_⟩
  rwa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, W.θ_lift]

theorem card_quot_le {Q : Type} [Group Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    (B : Subgroup Q) [B.Normal] {m : ℕ} {n : Lev} {T : Finset W.Δ}
    (hT : ∀ e : W.Δ, ∃ c ∈ T, W.X.θ (c⁻¹ * e : W.Δ) ∈ S.Vk m n)
    (hB : ∀ e : W.Δ, W.X.θ e ∈ S.Vk m n → f e ∈ B) : Nat.card (Q ⧸ B) ≤ T.card := by
  rw [← Nat.card_eq_finsetCard]
  refine card_le_of_cover ((QuotientGroup.mk' B).comp f)
    ((QuotientGroup.mk'_surjective B).comp hf) (fun c : T => c.1) fun e => ?_
  obtain ⟨c, hc, hc'⟩ := hT e
  exact ⟨⟨c, hc⟩, (QuotientGroup.eq_one_iff _).2 (hB _ hc')⟩

/-- Catching good elements after conjugation to diagonal form. -/
theorem catches {Q : Type} [Group Q] [Finite Q] (f : W.Δ →* Q) (hf : Function.Surjective f)
    {U : Subgroup W.X.E} (hU : IsOpen (U : Set W.X.E))
    (hker : ∀ e : W.Δ, (e : W.X.E) ∈ U → f e = 1) (B : Subgroup Q) [B.Normal]
    {n : Lev} (hn : n.1 ∣ S.d.level) {ε : ℝ}
    (h : ∀ (x y : W.Δ) (τ σ : Tor Z S.v), GPair S.d.k0 τ σ →
      S.cmp (W.X.θ x) = Tor.emb S.v τ → S.cmp (W.X.θ y) = Tor.emb S.v σ →
      S.out (W.X.θ x) ∈ W.Uo S.v n →
      (Nat.card (commSet (QuotientGroup.mk' B) (QuotientGroup.mk' B (f x))
        (QuotientGroup.mk' B (f y))) : ℝ) ≤ ε * Nat.card B) :
    (win f hf hU hker B).Catches (S.d.Good S.v) ε := by
  intro t ht
  obtain ⟨s, k, τ, σ, hts, hP, h1, h2, h3⟩ := S.exists_good ht
  refine ⟨s, hts, ?_⟩
  rw [win_ker]
  have := h (k⁻¹ * W.gam t * k) (k⁻¹ * W.gam s * k) τ σ hP h1 h2 (h3 ▸ S.out_good ht hn)

  set F := (QuotientGroup.mk' B).comp f
  change (Nat.card (commSet (QuotientGroup.mk' B) (F _) (F _)) : ℝ) ≤ _ at this
  change (Nat.card (commSet (QuotientGroup.mk' B) (F _) (F _)) : ℝ) ≤ _
  have e := card_commSet_conj (QuotientGroup.mk' B) (f k⁻¹) (F (W.gam t)) (F (W.gam s))
  change Nat.card (commSet _ (F k⁻¹ * _ * (F k⁻¹)⁻¹) (F k⁻¹ * _ * (F k⁻¹)⁻¹)) = _ at e
  rw [← map_inv, inv_inv] at e
  simp only [map_mul] at this
  rwa [e] at this

end Site

end

end LayerPart.NA
