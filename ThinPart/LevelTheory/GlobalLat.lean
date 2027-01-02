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

public import ThinPart.LevelTheory.AdZeta
public import ThinPart.LevelTheory.LocalBasis

@[expose] public section

set_option linter.all false

/-!
# Local models of a global Lie lattice and the total cost of bad places

A finitely generated spanning `𝓞 K`-module `L` in `K ^ n` closed under a semisimple bracket
`c` has at every prime `v` a local basis and an adjoint lattice. The sum over `v` of the
defects weighted by `log N v` is bounded by the logarithm of the norm of any nonzero element
of the discriminant ideal of `L`, and the sum of `(e_v - 1) log N v` by `log |d_K|`.
-/

namespace LevelTheory

open Finset Matrix ThinPart IsDedekindDomain NumberField Real

noncomputable section

namespace Place

variable {K : Type} [Field K] [NumberField K]

/-! ### Sums over primes -/

/-- `∑_v k_v log N v ≤ log N I` when `v ^ k_v ∣ I`. -/
theorem sum_mul_log_le {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (k : HeightOneSpectrum (𝓞 K) → ℕ) (hk : ∀ v ∈ s, v.asIdeal ^ k v ∣ I) :
    ∑ v ∈ s, (k v : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ log (Ideal.absNorm I) := by
  have hd : ∏ v ∈ s, v.asIdeal ^ k v ∣ I := prod_dvd_of_coprime
    (fun v _ w _ h => (Ideal.isCoprime_of_isMaximal
      (HeightOneSpectrum.asIdeal_injective.ne h)).pow) hk
  have hI0 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have h1 := Nat.le_of_dvd hI0 (map_dvd Ideal.absNorm hd)
  have h2 := Nat.pos_of_dvd_of_pos (map_dvd Ideal.absNorm hd) hI0
  rw [map_prod] at h1 h2
  simp only [map_pow] at h1 h2
  have : ∀ v ∈ s, (k v : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log ((Ideal.absNorm v.asIdeal ^ k v : ℕ) : ℝ) := fun v _ => by rw [Nat.cast_pow, log_pow]
  rw [sum_congr rfl this, ← log_prod fun v _ => by
    have := two_le_absNorm v; positivity, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast h2) (by exact_mod_cast h1)

theorem sum_ord_le {a : 𝓞 K} (ha : a ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, (ord (v.valuation K) (a : K) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      log (Algebra.norm ℤ a).natAbs := by
  rw [← Ideal.absNorm_span_singleton]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    (sum_mul_log_le (mt Ideal.span_singleton_eq_bot.1 ha) s
      (fun v => multiplicity v.asIdeal (Ideal.span {a})) fun v _ => pow_multiplicity_dvd _ _)
  rw [ord_coe v ha, Int.cast_natCast]

/-- Ramification is paid for by the discriminant. -/
theorem sum_ram_le (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, (((ofPrime v).e - 1 : ℕ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      log (discr K).natAbs := by
  rw [← absNorm_differentIdeal K (𝓞 K)]
  refine sum_mul_log_le differentIdeal_ne_bot s _ fun v _ => ?_
  have h0 : v.asIdeal.under ℤ ≠ ⊥ := fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  have : (v.asIdeal.under ℤ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance h0
  refine pow_sub_one_dvd_differentIdeal ℤ _ _ h0 ?_
  rw [ofPrime_e]
  conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ)]
  rw [Ideal.map_span, Set.image_singleton]
  simp [resChar]

/-- Primes above `p ≤ p₀` cost `O([K : ℚ])`. -/
theorem sum_small_le {p₀ : ℕ} (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, resChar v ≤ p₀) :
    ∑ v ∈ s, log (Ideal.absNorm v.asIdeal) ≤ Module.finrank ℚ K * log p₀.factorial := by
  have h0 : (p₀.factorial : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 p₀.factorial_ne_zero
  have := sum_mul_log_le (mt Ideal.span_singleton_eq_bot.1 h0) s (fun _ => 1) fun v hv => by
    rw [pow_one, Ideal.dvd_span_singleton, natCast_mem_iff]
    exact Nat.dvd_factorial (resChar_prime v).pos (hs v hv)
  simp only [Nat.cast_one, one_mul] at this
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, log_pow] at this

/-! ### Localization of global lattices -/

variable {n : ℕ} (v : HeightOneSpectrum (𝓞 K))

/-- The localization of a global lattice at `v`. -/
def loc (L : Submodule (𝓞 K) (Vec n K)) : Submodule (ofPrime v).O (Vec n K) :=
  Submodule.span _ (L : Set (Vec n K))

theorem mem_loc {L : Submodule (𝓞 K) (Vec n K)} {x : Vec n K} (hx : x ∈ L) : x ∈ loc v L :=
  Submodule.subset_span hx

theorem loc_le {L : Submodule (𝓞 K) (Vec n K)} {W : Submodule (ofPrime v).O (Vec n K)}
    (h : ∀ x ∈ L, x ∈ W) : loc v L ≤ W := Submodule.span_le.2 h

/-- `B (π ^ i O ^ n)` as a module. -/
def colMod {F : Type} [Field F] (P : Place F) (B : Matrix (Fin n) (Fin n) F) (i : ℤ) :
    Submodule P.O (Fin n → F) where
  carrier := P.colLat B i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a _ := fun ⟨y, hy, e⟩ => ⟨(a : F) • y,
    (Dv.smul (ds_zero_iff.2 a.2) hy).mono (by omega), e ▸ mulVec_smul B _ y⟩

theorem loc_induction {L : Submodule (𝓞 K) (Vec n K)} {p : Vec n K → Prop} {x : Vec n K}
    (hx : x ∈ loc v L) (mem : ∀ x ∈ L, p x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ a ∈ (ofPrime v).O, ∀ x, p x → p (a • x)) : p x :=
  Submodule.span_induction mem zero (fun x y _ _ => add x y) (fun a x _ => smul a a.2 x) hx

/-- Every global lattice has a local basis at `v`. -/
theorem exists_basis_loc {L : Submodule (𝓞 K) (Vec n K)} (hfg : L.FG)
    (hsp : Submodule.span K (L : Set (Vec n K)) = ⊤) :
    ∃ B : (Mat n K)ˣ, ∀ x, x ∈ loc v L ↔ x ∈ (ofPrime v).colLat B 0 := by
  obtain ⟨s, rfl⟩ := hfg
  obtain ⟨f, hf, h⟩ := exists_localBasis (ofVal_ofPrime v) (s := s)
    (by rwa [Submodule.span_span_of_tower] at hsp)
  refine ⟨((isUnit_iff_isUnit_det _).2 hf).unit, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · refine loc_le v (W := (ofPrime v).colMod (cols f) 0) (fun x hx => ?_) hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      exact ((ofPrime v).colMod (cols f) 0).smul_mem ⟨a, coe_mem_ofPrime v a⟩ hx
  · rintro ⟨y, hy, rfl⟩
    change cols f *ᵥ y ∈ _
    rw [← Ad.expand_mulVec]
    refine sum_mem fun m _ => ?_
    have : cols f *ᵥ Ad.bas m = (f m).1 := by ext l; simp [cols]
    rw [this]
    exact (loc v _).smul_mem ⟨y m, ds_zero_iff.1 (hy m)⟩
      (mem_loc v (Submodule.subset_span (f m).2))

theorem mulVec_mem_loc {L : Submodule (𝓞 K) (Vec n K)} {M : Mat n K}
    (h : ∀ x ∈ L, M *ᵥ x ∈ L) {x : Vec n K} (hx : x ∈ loc v L) : M *ᵥ x ∈ loc v L :=
  loc_induction v (p := fun x => M *ᵥ x ∈ loc v L) hx (fun x hx => mem_loc v (h x hx))
    (by simp) (fun x y hx hy => by rw [mulVec_add]; exact add_mem hx hy)
    (fun a ha x hx => by rw [mulVec_smul]; exact (loc v L).smul_mem ⟨a, ha⟩ hx)

theorem br_mem_loc {c : Bracket n K} {L : Submodule (𝓞 K) (Vec n K)}
    (h : ∀ x ∈ L, ∀ y ∈ L, br c x y ∈ L) {x y : Vec n K} (hx : x ∈ loc v L) (hy : y ∈ loc v L) :
    br c x y ∈ loc v L := by
  rw [← Ad.brL_apply]
  refine loc_induction v (p := fun x => Ad.brL c x y ∈ loc v L) hx (fun x hx => ?_)
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun a ha x hx => by rw [map_smul]; exact (loc v L).smul_mem ⟨a, ha⟩ hx)
  exact loc_induction v (p := fun y => Ad.brL c x y ∈ loc v L) hy (fun y hy => mem_loc v (h x hx y hy))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun a ha x hx => by rw [map_smul]; exact (loc v L).smul_mem ⟨a, ha⟩ hx)

end Place

namespace Ad

open Place AlgFilt

variable {F : Type} [Field F] [CharZero F] {n : ℕ} {P : Place F} {c : Bracket n F}

/-- The constant in the exponent of Lemma 6.3. -/
def badConst (n : ℕ) : ℕ := (n + 1) * (400 + 20 * (n * n)) + 2

/-- **Lemma 6.3** with exponent linear in `e + b`. -/
theorem AdLat.log_zeta_bad_le (T : AdLat P c) (N : ℕ) (H : Subgroup (aut P c)) {σ : ℝ}
    (hσ : 16 * ((n : ℝ) + 2) ≤ σ) :
    log (zeta ((T.bad N).Grp H) σ) ≤ badConst n * (P.e + T.b + 1) * log P.q := by
  have hq : (2 : ℝ) ≤ P.q := by exact_mod_cast P.two_le
  have hl : 0 ≤ log P.q := log_nonneg (by linarith)
  have h := (T.bad N).zeta_le H hσ
  set X : ℕ := (n + 1) * (16 * (loss (P.e + 1) T.b + (loss (P.e + 1) T.b + 1) + 1) +
    n * n * ((P.e + 1) * cdepth P.e T.b)) with hX
  have h' : zeta ((T.bad N).Grp H) σ ≤ 3 * (P.q : ℝ) ^ X := by
    refine h.trans (le_of_eq ?_)
    rw [← rpow_natCast, hX]; congr 2
    change _ * (((16 * (loss (P.e + 1) T.b + (loss (P.e + 1) T.b + 1) + 1) : ℕ) : ℝ) +
      ((n * n * ((P.e + 1) * cdepth P.e T.b) : ℕ) : ℝ)) = _
    push_cast; ring
  have hXle : X + 2 ≤ badConst n * (P.e + T.b + 1) := by
    have h1 := Nat.mul_le_mul_left (n * n) (cdepth_le P.e T.b)
    have h2 : 16 * (loss (P.e + 1) T.b + (loss (P.e + 1) T.b + 1) + 1) ≤
        400 * (P.e + T.b + 1) := by
      unfold loss; omega
    have h3 := Nat.mul_le_mul_left (n + 1) (Nat.add_le_add h2 h1)
    have : badConst n * (P.e + T.b + 1) = (n + 1) * (400 * (P.e + T.b + 1) +
        n * n * (20 * (P.e + T.b + 1))) + 2 * (P.e + T.b + 1) := by unfold badConst; ring
    omega
  rcases (zeta_nonneg (G := (T.bad N).Grp H) σ).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]; positivity
  have h3 : log 3 ≤ 2 * log P.q := by
    have := log_le_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ (P.q : ℝ) ^ 2 by nlinarith)
    rwa [log_pow] at this
  have h4 := log_le_log h0 h'
  rw [log_mul (by norm_num) (by positivity), log_pow] at h4
  have h5 : (X : ℝ) + 2 ≤ badConst n * (P.e + T.b + 1) := by exact_mod_cast hXle
  nlinarith [mul_le_mul_of_nonneg_right h5 hl]

/-! ### The local model of a global lattice -/

variable {K : Type} [Field K] [NumberField K] {ck : Bracket n K}
  {L : Submodule (𝓞 K) (Vec n K)}

/-- A local basis at `v` of a global Lie lattice. -/
structure LocModel (hc : IsSemisimple ck) (L : Submodule (𝓞 K) (Vec n K))
    (v : HeightOneSpectrum (𝓞 K)) where
  B : (Mat n K)ˣ
  mem : ∀ x, x ∈ loc v L ↔ x ∈ (ofPrime v).colLat B 0
  int : ∀ i j l, rebase ck B i j l ∈ (ofPrime v).O

namespace LocModel

variable {hc : IsSemisimple ck} {v : HeightOneSpectrum (𝓞 K)} (Y : LocModel hc L v)

theorem nonempty (hc : IsSemisimple ck) (hfg : L.FG)
    (hsp : Submodule.span K (L : Set (Vec n K)) = ⊤) (hbr : ∀ x ∈ L, ∀ y ∈ L, br ck x y ∈ L)
    (v : HeightOneSpectrum (𝓞 K)) : Nonempty (LocModel hc L v) := by
  obtain ⟨B, hB⟩ := exists_basis_loc v hfg hsp
  refine ⟨⟨B, hB, fun i j l => ds_zero_iff.1 ?_⟩⟩
  have hcol : ∀ i, (B : Mat n K) *ᵥ bas i ∈ loc v L := fun i =>
    (hB _).2 (mem_colLat.2 ⟨_, Dv.single i, rfl⟩)
  have := (mem_colLat_iff (isUnit_det_units B)).1 ((hB _).1 (br_mem_loc v hbr (hcol i) (hcol j)))
  rw [rebase, coe_units_inv]
  exact this l

/-- The adjoint lattice. -/
def T : AdLat (ofPrime v) (rebase ck Y.B) :=
  AdLat.ofDet (ofVal_ofPrime v) (isSemisimple_rebase hc Y.B) Y.int

/-- The defect is at most the valuation of the discriminant of any `n` vectors of `L`. -/
theorem b_le (x : Fin n → Vec n K) (hx : ∀ i, x i ∈ L) {a : 𝓞 K} (ha : a ≠ 0)
    (hdet : (Matrix.of fun i j => killing ck (x i) (x j)).det = a) :
    (Y.T.b : ℤ) ≤ ord (v.valuation K) (a : K) := by
  let A : Mat n K := Matrix.of fun l m => (((Y.B⁻¹ : (Mat n K)ˣ) : Mat n K) *ᵥ x m) l
  have hA : (ofPrime v).Dm 0 A := fun l m => by
    have := (mem_colLat_iff (isUnit_det_units Y.B)).1 ((Y.mem _).1 (mem_loc v (hx m))) l
    rwa [← coe_units_inv] at this
  have e : (Matrix.of fun i j => killing ck (x i) (x j)) = Aᵀ * killingMat (rebase ck Y.B) * A := by
    ext i j
    have hcol : ∀ i, A *ᵥ bas i = ((Y.B⁻¹ : (Mat n K)ˣ) : Mat n K) *ᵥ x i := fun i => by
      ext l; simp [A]
    have : (Aᵀ * killingMat (rebase ck Y.B) * A) i j =
        bas i ⬝ᵥ (Aᵀ * killingMat (rebase ck Y.B) * A) *ᵥ bas j := by simp
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hcol, hcol,
      ← kil_eq, killing_rebase, mulVec_inv_mulVec, mulVec_inv_mulVec, of_apply]
  rw [e, det_mul, det_mul, det_transpose] at hdet
  have ha' : (a : K) ≠ 0 := by simpa using ha
  have hA0 : A.det ≠ 0 := fun h => ha' (by rw [← hdet, h]; simp)
  have hK0 := Y.T.ss.nondeg.ne_zero
  have := (ofVal_ofPrime v).ord_nonneg hA0 hA.det
  rw [T, AdLat.ofDet_b, ← hdet, ord_mul (mul_ne_zero hA0 hK0) hA0, ord_mul hA0 hK0]
  omega

/-- The group of automorphisms preserving `L`, read in the local basis. -/
def grp (Γ : Subgroup (Mat n K)ˣ) (hΓ : ∀ g ∈ Γ, PreservesBracket ck (g : Mat n K))
    (hL : ∀ g ∈ Γ, ∀ x ∈ L, (g : Mat n K) *ᵥ x ∈ L) :
    Γ →* AdLat.aut (ofPrime v) (rebase ck Y.B) :=
  ((conjBy Y.B).comp Γ.subtype).codRestrict _ fun g =>
    conjBy_mem_aut (hΓ g g.2)
      (fun _ hx => (Y.mem _).1 (mulVec_mem_loc v (hL g g.2) ((Y.mem _).2 hx)))
      (fun _ hx => (Y.mem _).1 (mulVec_mem_loc v (hL _ (inv_mem g.2)) ((Y.mem _).2 hx)))

end LocModel

/-- The total cost of a set of bad places, each of which is ramified, divides the
discriminant `a` of the lattice, lies above a prime `≤ p₀`, or lies in `S₀`. -/
theorem sum_cost_le {hc : IsSemisimple ck} (Y : ∀ v, LocModel hc L v) (x : Fin n → Vec n K)
    (hx : ∀ i, x i ∈ L) {a : 𝓞 K} (ha : a ≠ 0)
    (hdet : (Matrix.of fun i j => killing ck (x i) (x j)).det = a) (p₀ : ℕ)
    (s S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, 1 < (ofPrime v).e ∨ a ∈ v.asIdeal ∨ resChar v ≤ p₀ ∨ v ∈ S₀) :
    ∑ v ∈ s, (((ofPrime v).e + (Y v).T.b + 1 : ℕ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      3 * log (discr K).natAbs + 3 * log (Algebra.norm ℤ a).natAbs +
        2 * (Module.finrank ℚ K * log p₀.factorial) +
        2 * ∑ v ∈ S₀, log (Ideal.absNorm v.asIdeal) := by
  classical
  have h1 := sum_ram_le s
  have h2 := sum_ord_le ha s
  have h3 := sum_small_le (p₀ := p₀) (s.filter fun v => resChar v ≤ p₀) fun v hv =>
    (mem_filter.1 hv).2
  have hl : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ log (Ideal.absNorm v.asIdeal) := fun v =>
    log_natCast_nonneg _
  have h4 : ∑ v ∈ s.filter (· ∈ S₀), log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S₀, log (Ideal.absNorm v.asIdeal) :=
    sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.1 hv).2) fun v _ _ => hl v
  rw [sum_filter] at h3 h4
  have key : ∑ v ∈ s, (((ofPrime v).e + (Y v).T.b + 1 : ℕ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ s, (3 * ((((ofPrime v).e - 1 : ℕ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
        3 * ((ord (v.valuation K) (a : K) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
        2 * (if resChar v ≤ p₀ then log (Ideal.absNorm v.asIdeal) else 0) +
        2 * (if v ∈ S₀ then log (Ideal.absNorm v.asIdeal) else 0)) := by
    refine sum_le_sum fun v hv => ?_
    have hb := (Y v).b_le x hx ha hdet
    have he := one_le_ofPrime_e v
    have ha' : (a : K) ≠ 0 := by simpa using ha
    have hdiv : a ∈ v.asIdeal → 1 ≤ ord (v.valuation K) (a : K) := fun h =>
      (val_lt_one ha').1 ((v.valuation_lt_one_iff_mem a).2 h)
    have hsv := hs v hv
    set l := log (Ideal.absNorm v.asIdeal)
    have hlv : 0 ≤ l := hl v
    generalize ord (v.valuation K) (a : K) = o at *
    generalize (ofPrime v).e = e at *
    generalize (Y v).T.b = b at *
    have hint : (e + b + 1 : ℤ) ≤ 3 * (e - 1) + 3 * o +
        2 * (if resChar v ≤ p₀ then 1 else 0) + 2 * (if v ∈ S₀ then 1 else 0) := by
      have hsv' := hsv.imp_right (Or.imp_left hdiv)
      rcases hsv' with h | h | h | h <;> split_ifs <;> omega
    have := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.2 hint) hlv
    rw [Nat.cast_sub he]
    push_cast at this ⊢
    refine this.trans (le_of_eq ?_)
    split_ifs <;> ring
  simp only [sum_add_distrib, ← mul_sum] at key
  linarith

end Ad

end

end LevelTheory
