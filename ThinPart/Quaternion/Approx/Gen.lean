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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Fin

@[expose] public section

set_option linter.all false

/-!
# An element of infinite order in `Γ_S`
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (Q sc emb pi qinv mul_qinv qinv_mul Bd Splits norm_eq_of_sub_lt
  nsub_eq_left norm_pi_lt norm_pi_pos pi_ne_zero norm_two_le trd_qmap)
open GapTheory.QF.Lattice (exists_sz_mul_le)

/-! ### Growth under repeated squaring -/

theorem trd_sq_eq {R : Type} [CommRing R] {a b : R} (x : Q R a b) :
    trd (x * x) = trd x ^ 2 - 2 * nrd x := by
  rw [GapTheory.QF.Algebra.sq_eq, GapTheory.QF.Algebra.trd_sub, GapTheory.QF.Algebra.trd_smul, GapTheory.QF.Algebra.trd_sc]; ring

theorem trd_sq' {R : Type} [CommRing R] {a b : R} (g : SL1 a b) :
    trd (g * g).val = trd g.val ^ 2 - 2 := by
  rw [SL1.val_mul, trd_sq_eq, g.norm_eq, mul_one]

theorem real_growth {t : ℝ} (ht : 2 < t) (f : ℕ → ℝ) (h0 : f 0 = t)
    (hs : ∀ n, f (n + 1) = f n ^ 2 - 2) (n : ℕ) : 2 + 4 ^ n * (t - 2) ≤ f n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, pow_succ]
    have h1 : 0 < (4 : ℝ) ^ n * (t - 2) := mul_pos (by positivity) (by linarith)
    nlinarith

theorem ultra_growth {F : Type} [NormedField F] [IsUltrametricDist F] (f : ℕ → F)
    (h0 : 1 < ‖f 0‖) (hs : ∀ n, f (n + 1) = f n ^ 2 - 2) (n : ℕ) :
    ‖f n‖ = ‖f 0‖ ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 < ‖f n ^ 2‖ := by
      rw [norm_pow, ih, ← pow_mul]; exact one_lt_pow₀ h0 (by positivity)
    rw [hs, nsub_eq_left (norm_two_le.trans_lt h1), norm_pow, ih, ← pow_mul, pow_succ]

/-- A pure element of square one in a split algebra. -/
theorem exists_sq_one {F : Type} [Field F] [CharZero F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Splits a b) : ∃ z : Q F a b, z.re = 0 ∧ bil z z = 1 := by
  obtain ⟨s, t, h⟩ := h
  by_cases hs : s = 0
  · subst hs
    have ht : t ≠ 0 := by rintro rfl; exact hb (by rw [← h]; ring)
    refine ⟨⟨0, 0, 0, 1 / (a * t)⟩, rfl, ?_⟩
    subst h; simp only [bil]; field_simp; ring
  · refine ⟨⟨0, t / s, 1 / s, 0⟩, rfl, ?_⟩
    subst h; simp only [bil]; field_simp; ring

theorem nrd_hyp {F : Type} [Field F] [CharZero F] {a b : F} {z : Q F a b} (hz : z.re = 0)
    (h1 : bil z z = 1) {c : F} (hc : c ≠ 0) :
    nrd (sc ((c + c⁻¹) / 2) + ((c - c⁻¹) / 2) • z) = 1 := by
  have : ∀ r l : F, nrd (sc r + l • z) = r ^ 2 - l ^ 2 * bil z z := fun r l => by
    simp [nrd, bil, hz]; ring
  rw [this, h1]; field_simp; ring

variable {k : Type} [Field k] [NumberField k]

theorem not_above_of_coprime {m n : ℕ} (hc : Nat.Coprime m n) {w : Place k} (hw : Above m w) :
    ¬ Above n w := fun h => by
  have h2 : ((Nat.gcd m n : ℕ) : 𝓞 k) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 k) (Nat.gcd_eq_gcd_ab m n)
    push_cast at this
    rw [this]
    exact add_mem (w.asIdeal.mul_mem_right _ ((nv_nat_lt_iff w m).1 hw))
      (w.asIdeal.mul_mem_right _ ((nv_nat_lt_iff w n).1 h))
  rw [hc, Nat.cast_one] at h2
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)

/-- A place outside `S` above a rational prime `p`. -/
theorem exists_place_out (S : Finset (Place k)) :
    ∃ (w : Place k) (p : ℕ), w ∉ S ∧ p.Prime ∧ Above p w := by
  have hN : 0 < ∏ v ∈ S, absN v := Finset.prod_pos fun v _ => absN_pos v
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (∏ v ∈ S, absN v + 1)
  have hne : Ideal.span {(p : 𝓞 k)} ≠ ⊤ := fun e => by
    have := congrArg Ideal.absNorm e
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top] at this
    have h1 := Nat.le_self_pow (Module.finrank_pos (R := ℤ) (M := 𝓞 k)).ne' p
    have := hp.two_le
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem : (p : 𝓞 k) ∈ M := hle (Ideal.mem_span_singleton_self _)
  let w : Place k := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
    (RingOfIntegers.not_isField k)⟩
  have hw : Above p w := (nv_nat_lt_iff w p).2 hmem
  refine ⟨w, p, fun hS => not_above_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun h => ?_) hw (above_of_dvd (Finset.dvd_prod_of_mem absN hS) (absN_lt w)), hp, hw⟩
  have := Nat.le_of_dvd hN h; omega

namespace Ctx

variable {X : Ctx k}

/-- No positive power of `γ` is scalar. -/
def InfOrd (γ : X.G) : Prop := ∀ n, 0 < n → pure (γ ^ n).val ≠ 0

theorem pure_pow_ne {w : Place k} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {g : X.G} (hg : At w ε (g.val - 1)) (h0 : pure g.val ≠ 0) {n : ℕ}
    (hn : ε < nv w (n : k)) : pure (g ^ n).val ≠ 0 := by
  have hc : nv w (g.val.re - 1) ≤ ε := re_sub_one g ▸ hg.re
  have hδ := (at_bil (pure_sub_one g ▸ hg.pure)).trans (mul_le_of_le_one_left hε hε1)
  have h := (pw_near hε hε1 hc hδ n).2
  set q := (pw g.val.re (bil (pure g.val) (pure g.val)) n).2
  have hq : nv w q = nv w n := norm_eq_of_sub_lt (by rw [← map_sub]; exact h.trans_lt hn)
  have hq0 : q ≠ 0 := fun e => by
    rw [e] at hq
    have : nv w (n : k) = 0 := by rw [← hq]; simp [nv]
    linarith
  rw [val_pow, pure_pow]
  exact smul_ne_zero hq0 h0

theorem at_pow_sub_one {w : Place k} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {g : X.G}
    (hg : At w ε (g.val - 1)) (n : ℕ) : At w ε ((g ^ n).val - 1) := by
  have h1 : X.toLoc w g ∈ cong (X.ia w) (X.ib w) ε hε :=
    mem_cong_of_le hε1 (by unfold At at hg; rwa [map_sub, map_one] at hg)
  have := pow_mem h1 n
  rw [← map_pow] at this
  unfold At; rw [map_sub, map_one]; exact this.2

/-- **Minkowski's lemma.** A nonscalar element close to `1` at `w` has infinite order. -/
theorem infOrd_of_deep {w : Place k} {p : ℕ} (hp : p.Prime) (hw : Above p w) {ε : ℝ}
    (hε : 0 ≤ ε) (hεp : ε < nv w (p : k)) {g : X.G} (hg : At w ε (g.val - 1))
    (h0 : pure g.val ≠ 0) : InfOrd g := by
  have hε1 : ε ≤ 1 := hεp.le.trans (itg_nat p w)
  intro n
  induction n using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨l, rfl⟩ := hd
      have hl : 0 < l := Nat.pos_of_mul_pos_left hn
      rw [pow_mul]
      exact ih l (lt_mul_left hl hp.one_lt) (at_pow_sub_one hε hε1 hg p)
        (pure_pow_ne hε hε1 hg h0 hεp) hl
    · have := not_above_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2 hd) hw
      exact pure_pow_ne hε hε1 hg h0 (by
        rw [nv_of_not_above this]; exact hεp.trans_le (itg_nat p w))

theorem eq_one_of_pure {w : Place k} {g : X.G} {ε : ℝ} (hε : ε < nv w (2 : k))
    (h0 : pure g.val = 0) (hg : At w ε (g.val - 1)) : g = 1 := by
  have h := nrd_eq_re g
  rw [h0, show bil (0 : X.D) 0 = 0 by simp [bil], sub_zero] at h
  have hc : nv w (g.val.re - 1) ≤ ε := re_sub_one g ▸ hg.re
  rcases sq_eq_one_iff.1 h with h | h
  · apply SL1.ext
    rw [← sc_add_pure g.val, h, h0, add_zero, GapTheory.QF.Algebra.sc_one, SL1.val_one]
  · rw [h, show (-1 - 1 : k) = -2 by norm_num] at hc
    simp only [nv, map_neg, norm_neg] at hc hε
    exact absurd hc (not_le.2 hε)

/-- Representatives of the colours of a family. -/
theorem exists_reps {α β : Type} (f : α → β) (P : α → Prop) (d : α) :
    ∃ r : β → α, ∀ x, P x → P (r (f x)) ∧ f (r (f x)) = f x := by
  classical
  refine ⟨fun c => if h : ∃ x, P x ∧ f x = c then h.choose else d, fun x hx => ?_⟩
  have h : ∃ y, P y ∧ f y = f x := ⟨x, hx, rfl⟩
  simp only [dite_eq_left h]
  exact h.choose_spec

/-- `Γ_S` is infinite. -/
def GamInf (X : Ctx k) (S : Finset (Place k)) : Prop :=
  ∀ F : Finset X.G, ∃ γ ∈ X.gam ↑S, γ ∉ F

theorem exists_infOrd {S : Finset (Place k)} (h : X.GamInf S) :
    ∃ γ ∈ X.gam ↑S, InfOrd γ := by
  classical
  obtain ⟨w, p, hwS, hp, hw⟩ := exists_place_out S
  have hp0 : 0 < nv w (p : k) := nv_pos w (Nat.cast_ne_zero.2 hp.ne_zero)
  have h20 : 0 < nv w (2 : k) := nv_pos w two_ne_zero
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (lt_min hp0 h20) (show ‖(p : Kv w)‖ < 1 from hw)
  have hM : 0 < p ^ d := pow_pos hp.pos d
  have hd' : nv w ((p ^ d : ℕ) : k) < min (nv w (p : k)) (nv w (2 : k)) := by
    rwa [Nat.cast_pow, nv_nat_pow]
  obtain ⟨β, _, f, hf⟩ := exists_classes_on (X := X) {w} hM
  have := Fintype.ofFinite β
  obtain ⟨r, hr⟩ := exists_reps (fun g : X.G => f g.val) (· ∈ X.gam ↑S) 1
  obtain ⟨g, hg, hgF⟩ := h (Finset.univ.image r)
  obtain ⟨hr1, hr2⟩ := hr g hg
  set g' := r (f g.val)
  have hdiff := hf _ _ (Set.forall_mem_singleton.2 (hg w hwS))
    (Set.forall_mem_singleton.2 (hr1 w hwS)) hr2.symm w rfl
  set γ := g'⁻¹ * g
  have hγ : At w (nv w ((p ^ d : ℕ) : k)) (γ.val - 1) := by
    have e : γ.val - 1 = star g'.val * (g.val - g'.val) := by
      rw [mul_sub, star_mul_self, g'.norm_eq, map_one]; rfl
    rw [e]; simpa using (hr1 w hwS).star.mul hdiff
  refine ⟨γ, mul_mem (inv_mem hr1) hg, infOrd_of_deep hp hw (norm_nonneg _)
    (hd'.trans_le (min_le_left _ _)) hγ fun h0 => hgF ?_⟩
  have : g' = g := inv_mul_eq_one.1 (eq_one_of_pure (hd'.trans_le (min_le_right _ _)) h0 hγ)
  exact this ▸ Finset.mem_image_of_mem r (Finset.mem_univ _)

/-- An infinite family of elements integral outside `S` with finitely many norms gives an
infinite `Γ_S`. -/
theorem gamInf_of {S : Finset (Place k)} {N : Finset k} (hN : ∀ ν ∈ N, Itg ν ∧ ν ≠ 0)
    (y : ℕ → X.D) (hy : ∀ n, ∀ v ∉ S, At v 1 (y n)) (hyN : ∀ n, nrd (y n) ∈ N)
    (hinf : ∀ F : Finset X.D, ∃ n, y n ∉ F) : X.GamInf S := by
  classical
  obtain ⟨β, _, f, hf⟩ := exists_quot_col (X := X) {v | v ∉ S} N hN
  have := Fintype.ofFinite β
  obtain ⟨r, hr⟩ := exists_reps (fun n => f (y n)) (fun _ => True) 0
  have key := fun n => hf _ _ (hy n) (hy (r (f (y n)))) (hyN _) (hr n trivial).2.symm
  let γ : ℕ → X.G := fun n => quo _ _ (key n).1 (hN _ (hyN _)).2
  intro F
  obtain ⟨n, hn⟩ := hinf ((F ×ˢ (Finset.univ : Finset β)).image fun q => q.1.val * y (r q.2))
  refine ⟨γ n, (key n).2, fun hF => hn (Finset.mem_image.2 ⟨(γ n, f (y n)), by simpa using hF, ?_⟩)⟩
  change y n * qinv (y _) * y _ = y n
  rw [mul_assoc, qinv_mul (hN _ (hyN _)).2, mul_one]

/-! ### A finite split place -/

theorem trd_loc (v : Place k) (x : X.D) : trd (X.loc v x) = emb v (trd x) := trd_qmap _ _

/-- A global element with nonintegral trace at `v`, integral at the other places above
`absN v`. -/
theorem exists_seed_fin {v : Place k} (hv : Splits (emb v X.a) (emb v X.b)) :
    ∃ h : X.G, 1 < nv v (trd h.val) ∧ ∀ w, Above (absN v) w → w ≠ v → At w 1 h.val := by
  classical
  obtain ⟨z, hz, h1⟩ := exists_sq_one ((map_ne_zero _).2 X.a_ne) ((map_ne_zero _).2 X.b_ne) hv
  let g : X.Gv v := ⟨_, nrd_hyp hz h1 (pi_ne_zero v)⟩
  have hg : trd g.val = pi v + (pi v)⁻¹ := by
    change 2 * ((sc ((pi v + (pi v)⁻¹) / 2) + ((pi v - (pi v)⁻¹) / 2) • z : X.Dv v)).re = _
    simp [hz]; ring
  have hgt : 1 < ‖trd g.val‖ := by
    have : 1 < ‖(pi v)⁻¹‖ := by rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pi_pos v, norm_pi_lt v⟩
    rw [hg, GapTheory.QF.Algebra.nadd_eq_right ((norm_pi_lt v).trans this)]; exact this
  obtain ⟨s, hs, hsv⟩ := exists_conj_bd g.val (1 : X.Dv v) one_pos
  obtain ⟨d, hd⟩ := exists_pow_pi_le v hs
  let W := (finite_above (k := k) (absN_pos v)).toFinset
  have hvW : v ∈ W := (Set.Finite.mem_toFinset _).2 (absN_lt v)
  let G' : ∀ w, X.Gv w := Function.update (fun _ => 1) v g
  obtain ⟨h, hh⟩ := weak W G' d
  refine ⟨h, ?_, fun w hw hne => ?_⟩
  · have := hh v hvW
    simp only [G', Function.update_self] at this
    have h2 := hsv _ (this.2.mono hd)
    rw [mul_one, mul_sub, mul_one, ← SL1.val_mul, mul_inv_cancel_left] at h2
    have h3 := h2.trd
    rw [GapTheory.QF.Algebra.trd_sub, val_toLoc, trd_loc] at h3
    rw [nv, norm_eq_of_sub_lt (h3.trans_lt hgt)]; exact hgt
  · have := hh w ((Set.Finite.mem_toFinset _).2 hw)
    simp only [G', Function.update_of_ne hne, inv_one, one_mul] at this
    exact this.1

theorem trd_pow_two_pow (h : X.G) (n : ℕ) :
    trd (h ^ 2 ^ (n + 1)).val = trd (h ^ 2 ^ n).val ^ 2 - 2 := by
  rw [pow_succ, pow_mul, pow_two, trd_sq']

theorem trd_iter_norm {v : Place k} {h : X.G} (ht : 1 < nv v (trd h.val)) (n : ℕ) :
    nv v (trd (h ^ 2 ^ n).val) = nv v (trd h.val) ^ 2 ^ n := by
  have := ultra_growth (fun n => emb v (trd (h ^ 2 ^ n).val)) (by simpa using ht)
    (fun n => by simp only [trd_pow_two_pow, map_sub, map_pow, map_ofNat]) n
  simpa using this

theorem at_pow {v : Place k} {g : X.G} (hg : At v 1 g.val) (n : ℕ) : At v 1 (g ^ n).val := by
  have := pow_mem (toLoc_mem_K_zero.2 hg) n
  rw [← map_pow] at this
  exact toLoc_mem_K_zero.1 this

theorem gamInf_of_fin {S : Finset (Place k)} {v : Place k} (hvS : v ∈ S)
    (hv : Splits (emb v X.a) (emb v X.b)) : X.GamInf S := by
  obtain ⟨h, ht, hint⟩ := exists_seed_fin hv
  obtain ⟨C, hC⟩ := X.exists_moved_short (absN_pos v)
  obtain ⟨N, hN, hmem⟩ := X.exists_norms C
  choose y hy0 hyo hyi hyC using fun n : ℕ => hC (h ^ 2 ^ n)
  refine gamInf_of hN y (fun n w hw => ?_)
    (fun n => hmem _ (hy0 n) (itg_nrd_of (hyo n) (hyi n)) (hyC n)) fun F => ?_
  · by_cases ha : Above (absN v) w
    · have := (at_pow (hint w ha fun e => hw (e ▸ hvS)) (2 ^ n)).mul1 (hyi n w ha)
      rwa [val_mul_star] at this
    · exact hyo n w ha
  let B : X.D → ℝ := fun y => ‖GapTheory.QF.Algebra.coord (X.loc v (qinv y))‖
  have hBy : ∀ y, At v (B y) (qinv y) := fun y i => norm_le_pi_norm _ i
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ y ∈ F, B y) ht
  refine ⟨n, fun hF => hn.not_ge ?_⟩
  have h1 : At v (B (y n)) (star (h ^ 2 ^ n).val) := by
    have := (hyi n v (absN_lt v)).mul (hBy (y n))
    rwa [one_mul, mul_assoc, mul_qinv (X.div _ (hy0 n)), mul_one] at this
  have h2 : nv v (trd (h ^ 2 ^ n).val) ≤ B (y n) := by
    have := Bd.trd h1
    rwa [trd_loc, GapTheory.QF.Algebra.trd_star] at this
  rw [trd_iter_norm ht] at h2
  exact (pow_le_pow_right₀ ht.le (Nat.lt_two_pow_self).le).trans (h2.trans
    (Finset.single_le_sum (f := B) (fun y _ => norm_nonneg _) hF))

/-! ### A real split place -/

/-- A global element with trace larger than `2` at `σ`. -/
theorem exists_seed_real (σ : k →+* ℝ) (hσ : 0 < σ X.a ∨ 0 < σ X.b) :
    ∃ h : X.G, 2 < σ (trd h.val) := by
  obtain ⟨e, he, hδ⟩ : ∃ e : X.D, e.re = 0 ∧ 0 < σ (bil e e) := by
    rcases hσ with h | h
    · exact ⟨⟨0, 1, 0, 0⟩, rfl, by simpa [bil] using h⟩
    · exact ⟨⟨0, 0, 1, 0⟩, rfl, by simpa [bil] using h⟩
  obtain ⟨c, hc⟩ := exists_nat_gt (σ (bil e e) + 1)
  have hc1 : (1 : ℝ) < c := by linarith
  have hn : nrd (sc (c : k) + e) = (c : k) ^ 2 - bil e e := by simp [nrd, bil, he]; ring
  have hpos : 0 < (c : ℝ) ^ 2 - σ (bil e e) := by nlinarith
  have hn0 : nrd (sc (c : k) + e) ≠ 0 := fun h0 => hpos.ne' (by
    simpa [hn] using congrArg σ h0)
  refine ⟨⟨sqn _, nrd_sqn hn0⟩, ?_⟩
  change 2 < σ (trd (sqn _))
  have ht : trd (sqn (sc (c : k) + e)) = 2 + 4 * bil e e / nrd (sc (c : k) + e) := by
    rw [sqn, GapTheory.QF.Algebra.trd_smul, trd_sq_eq]
    have : trd (sc (c : k) + e) = 2 * (c : k) := by simp [trd, he]
    rw [this]
    field_simp
    rw [hn]; ring
  rw [ht, hn]
  simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_natCast, map_ofNat]
  have : 0 < 4 * σ (bil e e) / ((c : ℝ) ^ 2 - σ (bil e e)) := by positivity
  linarith

theorem trd_iter_real (σ : k →+* ℝ) {h : X.G} (ht : 2 < σ (trd h.val)) (n : ℕ) :
    2 + 4 ^ n * (σ (trd h.val) - 2) ≤ σ (trd (h ^ 2 ^ n).val) := by
  refine real_growth ht (fun n => σ (trd (h ^ 2 ^ n).val)) (by simp) (fun n => ?_) n
  rw [trd_pow_two_pow]
  simp only [map_sub, map_pow, map_ofNat]

theorem exists_trd_le {w : InfinitePlace k} (hw : w.IsReal) (C : ℝ) :
    ∃ B : ℝ, ∀ x : X.D, GapTheory.QF.Lattice.sz (X.inf x) ≤ C →
      InfinitePlace.embedding_of_isReal hw (trd x) ≤ B := by
  obtain ⟨B, hB⟩ := GapTheory.QF.Lattice.exists_bound_of_continuous (a := X.a) (b := X.b)
    (fun x => (2 : ℝ) * x.re.1 ⟨w, hw⟩)
    (continuous_const.mul ((continuous_apply _).comp (continuous_fst.comp
      (GapTheory.QF.Lattice.continuous_coord (a := X.a) (b := X.b) 0)))) C
  refine ⟨B, fun x hx => ?_⟩
  have := hB _ hx
  rw [trd, map_mul, map_ofNat]
  exact (le_abs_self _).trans this

theorem gamInf_of_real (S : Finset (Place k)) {w : InfinitePlace k} (hw : w.IsReal)
    (hσ : 0 < InfinitePlace.embedding_of_isReal hw X.a ∨
      0 < InfinitePlace.embedding_of_isReal hw X.b) : X.GamInf S := by
  set σ := InfinitePlace.embedding_of_isReal hw
  obtain ⟨h, ht⟩ := exists_seed_real σ hσ
  obtain ⟨C, hC⟩ := X.exists_short
  obtain ⟨N, hN, hmem⟩ := X.exists_norms C
  have hsh : ∀ n : ℕ, ∃ y : X.D, y ≠ 0 ∧ InO y ∧ GapTheory.QF.Lattice.sz (X.inf (star (h ^ 2 ^ n).val * y)) ≤ C :=
    fun n => by
      have h1 : nrd (star (h ^ 2 ^ n).val) = 1 := by rw [nrd_star, SL1.norm_eq]
      obtain ⟨z, -, hz, hzC⟩ := hC (star (h ^ 2 ^ n).val) ⊤ (by rw [h1]; exact one_ne_zero)
        (by simp) (by rw [h1]; simp [vl, GapTheory.QF.Lattice.vol])
      exact ⟨_, fun e => hz (GapTheory.QF.Lattice.β_injective (e.trans (map_zero _).symm)),
        inO_lat z, hzC⟩
  choose y hy0 hyO hyC using hsh
  refine gamInf_of hN y (fun n v _ => hyO n v) (fun n => ?_) fun F => ?_
  · rw [← nrd_star_mul (h ^ 2 ^ n)]
    exact hmem _ (fun e => hy0 n (by rw [← val_mul_star (h ^ 2 ^ n) (y n), e, mul_zero]))
      (by rw [nrd_star_mul]; exact fun v => nv_nrd_le (hyO n v)) (hyC n)
  let B : X.D → ℝ := fun y => GapTheory.QF.Lattice.sz (X.inf (qinv y))
  obtain ⟨C', hC'⟩ := exists_sz_mul_le (a := X.a) (b := X.b) C (∑ y ∈ F, B y)
  obtain ⟨T, hT⟩ := exists_trd_le (X := X) hw C'
  have hd : 0 < σ (trd h.val) - 2 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (σ (trd h.val) - 2)) (one_lt_two.trans
    (show (2 : ℝ) < 4 by norm_num))
  rw [div_lt_iff₀ hd] at hn
  refine ⟨n, fun hF => ?_⟩
  have h1 := hC' _ _ (hyC n) (Finset.single_le_sum (f := B)
    (fun y _ => GapTheory.QF.Lattice.sz_nonneg _) hF)
  rw [← map_mul, mul_assoc, mul_qinv (X.div _ (hy0 n)), mul_one] at h1
  have h2 := hT _ h1
  rw [GapTheory.QF.Algebra.trd_star] at h2
  have h3 := trd_iter_real σ ht n
  linarith


end Ctx

end GapTheory.QF.Approx

end
