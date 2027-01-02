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

public import ThinPart.Shared.Tor.Real

@[expose] public section

set_option linter.all false

/-!
# Openness of closures at arbitrary primes

Let `w` be a prime of a Galois extension `L / k`. Elements of `L` fixed by the decomposition
group of `w` are approximated at `w` by elements of `k`. If a group `H` of automorphisms
contains the conjugates, under finitely many automorphisms spanning a lattice of matrices, of
the powers of one nontrivial element close to `1`, then every automorphism over `L` fixed by
the decomposition group and close to `1` lies in the closure of `H` at `w`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith Shared.Tor Shared.Torus NumberField
open LevelTheory.Ad (proj_ad dual defect sub_ad_proj)
open IsDedekindDomain

noncomputable section

/-! ### Primes above primes -/

section Ext
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

variable (k) in
/-- The prime below `w`. -/
abbrev und (w : Pm L) : Pm k := w.under (𝓞 k)

variable (k) in
/-- The ramification index. -/
abbrev ram (w : Pm L) : ℕ := w.asIdeal.ramificationIdx (𝓞 k)

theorem ram_pos (w : Pm L) : 0 < ram k w :=
  have : w.asIdeal.LiesOver (und k w).asIdeal := ⟨rfl⟩
  Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (und k w).ne_bot

theorem ord_alg (w : Pm L) (x : k) : ord w (algebraMap k L x) = ram k w * ord (und k w) x := by
  have : w.asIdeal.LiesOver (und k w).asIdeal := ⟨rfl⟩
  rw [ord, ord, ← HeightOneSpectrum.valuation_liesOver L (und k w) w x, WithZero.log_pow]
  simp

theorem dp_alg_iff (w : Pm L) (i : ℤ) (x : k) :
    Dp w (ram k w * i) (algebraMap k L x) ↔ Dp (und k w) i x := by
  rw [dp_iff', dp_iff', ord_alg, map_eq_zero]
  have : (0 : ℤ) < ram k w := by exact_mod_cast ram_pos (k := k) w
  rw [mul_le_mul_iff_right₀ this]

theorem dp_alg_zero (w : Pm L) (x : k) : Dp w 0 (algebraMap k L x) ↔ Dp (und k w) 0 x := by
  simpa using dp_alg_iff w 0 x

theorem dp_alg {w : Pm L} {i : ℕ} {x : k} (h : Dp (und k w) i x) :
    Dp w i (algebraMap k L x) := by
  refine ((dp_alg_iff w i x).2 h).mono ?_
  have : (1 : ℤ) ≤ ram k w := by exact_mod_cast ram_pos (k := k) w
  nlinarith

theorem mem_und {w : Pm L} {a : 𝓞 k} : a ∈ (und k w).asIdeal ↔ Dp w 1 (algebraMap k L a) := by
  exact (dp_one_coe (w := w) (a := algebraMap (𝓞 k) (𝓞 L) a)).symm

theorem ord_alg_unit {w : Pm L} {a : 𝓞 k} (ha : a ∉ (und k w).asIdeal) :
    ord w (algebraMap k L a) = 0 := by rw [ord_alg, ord_coe_eq_zero ha, mul_zero]

theorem ne_zero_of_nmem {v : Pm k} {a : 𝓞 k} (ha : a ∉ v.asIdeal) : (a : k) ≠ 0 := fun e =>
  ha (by rw [show a = 0 from RingOfIntegers.coe_injective e]; exact zero_mem _)

theorem rc_und (w : Pm L) : rc (und k w) = rc w := by
  have : (rc w : 𝓞 k) ∈ (und k w).asIdeal := by
    change algebraMap (𝓞 k) (𝓞 L) _ ∈ w.asIdeal
    rw [map_natCast, nat_mem_iff]
  exact (Nat.prime_dvd_prime_iff_eq (rc_prime _) (rc_prime _)).1 ((nat_mem_iff _).1 this)

theorem exists_over (v : Pm k) : ∃ w : Pm L, und k w = v := by
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
    HeightOneSpectrum.ext h.over.symm⟩

theorem und_mv (σ : L ≃ₐ[k] L) (w : Pm L) : und k (mv σ w) = und k w := by
  ext a
  rw [mem_und, mem_und, dp_mv_alg]

theorem Orb.und_eq {w w' : Pm L} (h : Orb k w w') : und k w' = und k w :=
  let ⟨σ, e⟩ := h; e ▸ und_mv σ w

/-- Approximation of a local integer by an integer. -/
theorem exists_apx_int {v : Pm k} {x : k} (hx : Dp v 0 x) (K : ℕ) :
    ∃ θ : 𝓞 k, Dp v K (x - θ) := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer (dp_zero_iff.1 hx)
    (Units.mk0 (WithZero.exp (-(K : ℤ))) WithZero.exp_ne_zero)
  exact ⟨a, Dp.comm (le_of_lt ha)⟩

theorem exists_apx_int' {w : Pm L} {x : k} (hx : Dp w 0 (algebraMap k L x)) (K : ℤ) :
    ∃ θ : 𝓞 k, Dp w K (algebraMap k L (x - θ)) :=
  let ⟨θ, h⟩ := exists_apx_int ((dp_alg_zero w x).1 hx) K.toNat
  ⟨θ, (dp_alg h).mono (Int.self_le_toNat K)⟩

end Ext

/-! ### The decomposition group -/

section Dec
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {D : ℕ}

variable (k) in
/-- The decomposition group of `w`. -/
def dec (w : Pm L) : Finset (L ≃ₐ[k] L) :=
  open Classical in univ.filter fun σ => mv σ w = w

theorem mem_dec {w : Pm L} {σ : L ≃ₐ[k] L} : σ ∈ dec k w ↔ mv σ w = w := by
  simp [dec]

theorem one_mem_dec (w : Pm L) : (1 : L ≃ₐ[k] L) ∈ dec k w := mem_dec.2 (mv_one w)

theorem dp_dec {w : Pm L} {σ : L ≃ₐ[k] L} (hσ : σ ∈ dec k w) {i : ℤ} {x : L} :
    Dp w i (σ x) ↔ Dp w i x := by
  conv_lhs => rw [← mem_dec.1 hσ]
  exact dp_mv σ w i x

/-- An integer close to `1` at `w` and close to `0` at the other primes of its orbit. -/
theorem exists_idem (w : Pm L) (K : ℕ) : ∃ η : L, (∀ w', Dp w' 0 η) ∧ Dp w K (η - 1) ∧
    ∀ σ : L ≃ₐ[k] L, σ ∉ dec k w → Dp w K (σ η) := by
  classical
  choose a ha haw hoff using fun σ : L ≃ₐ[k] L => exists_gen (mv σ⁻¹ w)
  let a' : (L ≃ₐ[k] L) → 𝓞 L := fun σ => if σ ∈ dec k w then 1 else a σ
  let b : 𝓞 L := ∏ σ, a' σ
  have hbw : b ∉ w.asIdeal := fun h => by
    obtain ⟨σ, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    simp only [a'] at h
    split_ifs at h with hσ
    · exact (Ideal.ne_top_iff_one _).1 w.isPrime.ne_top h
    · refine hoff σ w (fun e => hσ (mem_dec.2 ?_)) h
      conv_lhs => rw [e]
      exact mv_inv_mv σ w
  have hb : b ≠ 0 := fun e => hbw (e ▸ zero_mem _)
  have hp := (rc_prime w).pos
  obtain ⟨n, hn, hu⟩ := exists_pow_unG hb (pow_pos hp K)
  have hu' := pow_mem hu K
  refine ⟨((b ^ (n * K) : 𝓞 L) : L), fun w' => dp_coe w' _, ?_, fun σ hσ => ?_⟩
  · have := (hu' w hbw).2
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_mk0] at this
    simpa using this.mono (le_ord_pow hp K dvd_rfl)
  · have h1 : b ∈ (mv σ⁻¹ w).asIdeal := Ideal.IsPrime.prod_mem_iff.2
      ⟨σ, mem_univ _, by simp only [a', if_neg hσ]; exact haw σ⟩
    have h2 := dp_one_coe.2 ((mem_mv σ _ b).2 h1)
    rw [mv_inv_mv, coe_gI] at h2
    have h3 := h2.pow (n * K)
    rw [← map_pow] at h3
    refine (show Dp w _ (σ (((b ^ (n * K) : 𝓞 L)) : L)) by simpa using h3).mono ?_
    have : K ≤ n * K := Nat.le_mul_of_pos_left K hn
    omega

/-- The action of `σ` on vectors. -/
def gv (σ : L ≃ₐ[k] L) : Vec D L →+ Vec D L := (σ : L →+ L).compLeft (Fin D)

theorem gv_apply (σ : L ≃ₐ[k] L) (x : Vec D L) : gv σ x = σ ∘ x := rfl

theorem gv_smul (σ : L ≃ₐ[k] L) (r : L) (x : Vec D L) : gv σ (r • x) = σ r • gv σ x :=
  funext fun _ => map_mul σ _ _

theorem gv_mul (σ τ : L ≃ₐ[k] L) (x : Vec D L) : gv (σ * τ) x = gv σ (gv τ x) := rfl

theorem gv_one (x : Vec D L) : gv (1 : L ≃ₐ[k] L) x = x := rfl

/-- The sum over the decomposition group. -/
def dsum (w : Pm L) (z : Vec D L) : Vec D L := ∑ σ ∈ dec k w, gv σ z

/-- Fixed by the decomposition group. -/
def Fx (w : Pm L) (y : Vec D L) : Prop := ∀ σ ∈ dec k w, gv σ y = y

theorem fx_dsum (w : Pm L) (z : Vec D L) : Fx (k := k) w (dsum (k := k) w z) := fun τ hτ => by
  rw [dsum, map_sum]
  refine sum_nbij' (τ * ·) (τ⁻¹ * ·) (fun σ hσ => ?_) (fun σ hσ => ?_) (by simp) (by simp)
    fun σ _ => rfl
  · rw [mem_dec, mv_mul, mem_dec.1 hσ, mem_dec.1 hτ]
  · rw [mem_dec, mv_mul, mem_dec.1 hσ]
    conv_lhs => rw [← mem_dec.1 hτ]
    rw [← mv_mul, inv_mul_cancel, mv_one]

/-- Sums over the decomposition group are approximated by vectors over `k`. -/
theorem exists_apx_dsum (w : Pm L) (z : Vec D L) (K : ℤ) :
    ∃ x : Vec D k, Dv w K (upv L x - dsum (k := k) w z) := by
  classical
  obtain ⟨l, hl⟩ := exists_bd z
  obtain ⟨η, h0, h1, h2⟩ := exists_idem (k := k) w (K.toNat + l)
  refine ⟨fun i => Algebra.trace k L (η * z i), fun i => ?_⟩
  have e : upv L (fun i => Algebra.trace k L (η * z i)) i - dsum (k := k) w z i =
      ∑ σ : L ≃ₐ[k] L, if σ ∈ dec k w then σ ((η - 1) * z i) else σ η * σ (z i) := by
    change algebraMap k L (Algebra.trace k L _) - (∑ σ ∈ dec k w, gv σ z) i = _
    rw [trace_eq_sum_automorphisms, Finset.sum_apply,
      show ∑ σ ∈ dec k w, gv σ z i = ∑ σ : L ≃ₐ[k] L, if σ ∈ dec k w then σ (z i) else 0 by
        rw [sum_ite_mem, univ_inter]; rfl, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [sub_mul]
  rw [Pi.sub_apply, e]
  refine dp_sum _ fun σ _ => ?_
  split_ifs with hσ
  · exact (dp_dec hσ).2 (h1.mul' (hl w i) (by push_cast; omega))
  · have h3 := (dp_mv σ (mv σ⁻¹ w) _ _).2 (hl (mv σ⁻¹ w) i)
    rw [mv_inv_mv] at h3
    exact (h2 σ hσ).mul' h3 (by push_cast; omega)

theorem exists_apx_fx {w : Pm L} {y : Vec D L} (hy : Fx (k := k) w y) (K : ℤ) :
    ∃ x : Vec D k, Dv w K (upv L x - y) := by
  have hn : ((dec k w).card : L) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨1, one_mem_dec w⟩).ne'
  have := exists_apx_dsum (k := k) w (((dec k w).card : L)⁻¹ • y) K
  rwa [dsum, sum_congr rfl fun σ hσ => (by rw [gv_smul, map_inv₀, map_natCast, hy σ hσ] :
    _ = ((dec k w).card : L)⁻¹ • y), sum_const, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    mul_inv_cancel₀ hn, one_smul] at this

end Dec

/-! ### Lossy bounds -/

section Loss
variable {D : ℕ} {L : Type} [Field L] [NumberField L]

/-- `ad` and `lproj` lose at most `Q` in depth at `w`. -/
structure Ls (w : Pm L) (c : Bracket D L) (Q : ℤ) : Prop where
  bas : ∀ i, Dm w (-Q) (ad c (Pi.single i 1))
  du : ∀ i, Dm w (-Q) (ad c (dual c i))

theorem exists_ls (w : Pm L) (c : Bracket D L) : ∃ Q : ℕ, ∀ Q' : ℤ, Q ≤ Q' → Ls w c Q' := by
  obtain ⟨l, hl⟩ := exists_bdm fun i => ad c (Pi.single i 1)
  obtain ⟨l', hl'⟩ := exists_bdm fun i => ad c (dual c i)
  exact ⟨l + l', fun Q h => ⟨fun i => (hl w i).mono (by omega), fun i => (hl' w i).mono (by omega)⟩⟩

theorem dm_cju' {w : Pm L} {s : (Mat D L)ˣ} {Q i : ℤ} (hs : Dm w (-Q) (s : Mat D L))
    (hs' : Dm w (-Q) ((s⁻¹ : (Mat D L)ˣ) : Mat D L)) {A : Mat D L} (h : Dm w i A) :
    Dm w (i - 2 * Q) (cju s A) := (hs.mul h).mul' hs' (by omega)

theorem cju_sub {s : (Mat D L)ˣ} (A B : Mat D L) : cju s (A - B) = cju s A - cju s B :=
  map_sub (cjuHom s) A B

theorem cg_conj' {w : Pm L} {s h : (Mat D L)ˣ} {Q i : ℤ} (hs : Dm w (-Q) (s : Mat D L))
    (hs' : Dm w (-Q) ((s⁻¹ : (Mat D L)ˣ) : Mat D L)) (hh : Cg w i h) :
    Cg w (i - 2 * Q) (s * h * s⁻¹) := by
  have := dm_cju' hs hs' hh
  rwa [cju_sub, cju_one] at this

namespace Ls
variable {w : Pm L} {c : Bracket D L} {Q : ℤ} (G : Ls w c Q) {i : ℤ}
include G

theorem adm {x : Vec D L} (hx : Dv w i x) : Dm w (i - Q) (ad c x) := by
  rw [← LevelTheory.Ad.expand x, ← adL_apply, map_sum]
  exact dm_sum _ fun a _ => by
    rw [map_smul]; exact Dm.smul' (hx a) (G.bas a) (by omega)

theorem prj {A : Mat D L} (hA : Dm w i A) : Dv w (i - Q) (lproj c A) := fun a =>
  (hA.mul' (G.du a) (by omega)).trace

theorem dfc {g : Mat D L} (hg : PreservesBracket c g) (h : Dm w i (g - 1))
    (hc : IsSemisimple c) : Dm w (i + i - 2 * Q) (g - 1 - ad c (lproj c (g - 1))) :=
  dm_of_mulVec fun b => by
    rw [sub_ad_proj hc]
    have e : defect c (g - 1) (Pi.single b 1) = ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1) := by
      rw [defect, sub_mulVec, one_mulVec, ad_sub', sub_mul, one_mul, mul_ad_of_preserves hg]; noncomm_ring
    rw [e]
    rw [show (∑ j, (ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1) * ad c (dual c j)).trace •
        (LevelTheory.Ad.bas j : Vec D L)) =
        lproj c (ad c ((g - 1) *ᵥ Pi.single b 1) * (g - 1)) from LevelTheory.Ad.expand _]
    exact ((G.prj ((G.adm (h.mulVec' (dv_single b) (l := i) (by omega))).mul h)).neg).mono
      (by omega)

end Ls

/-! ### Layers -/

variable {w : Pm L} {c : Bracket D L} {H : Subgroup (Mat D L)ˣ} {i j : ℤ}

/-- `X` is the leading term of an element of `H` of depth `i`, up to depth `j`. -/
def Ly (w : Pm L) (c : Bracket D L) (H : Subgroup (Mat D L)ˣ) (i j : ℤ) (X : Vec D L) : Prop :=
  Dm w i (ad c X) ∧ ∃ h ∈ H, Dm w j ((h : Mat D L) - 1 - ad c X)

namespace Ly
variable {X Y : Vec D L} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ i + i)

theorem zero : Ly w c H i j 0 :=
  ⟨by rw [ad_zero]; exact dm_zero, 1, one_mem _, by
    rw [Units.val_one, sub_self, ad_zero, sub_self]; exact dm_zero⟩

include hij in
theorem cg {h : (Mat D L)ˣ} (hX : Dm w i (ad c X))
    (e : Dm w j ((h : Mat D L) - 1 - ad c X)) : Cg w i h := by
  unfold Cg; simpa using (e.mono hij).add hX

include hij hj

theorem add (h : Ly w c H i j X) (h' : Ly w c H i j Y) : Ly w c H i j (X + Y) := by
  obtain ⟨hX, g, hg, e⟩ := h
  obtain ⟨hY, g', hg', e'⟩ := h'
  refine ⟨by rw [ad_add]; exact hX.add hY, g * g', mul_mem hg hg', ?_⟩
  have := (((mul_sub_one (cg hij hX e) (cg hij hY e')).mono hj).add e).add e'
  convert this using 1; rw [ad_add, Units.val_mul]; abel

include hi in
theorem neg (h : Ly w c H i j X) : Ly w c H i j (-X) := by
  obtain ⟨hX, g, hg, e⟩ := h
  refine ⟨by rw [ad_neg']; exact hX.neg, g⁻¹, inv_mem hg, ?_⟩
  have h1 := cg hij hX e
  have := ((mul_sub_one h1 (h1.inv hi)).mono hj).add e
  rw [Units.mul_inv] at this
  convert this.neg using 1; rw [ad_neg']; abel

omit hj in
theorem congr (h : Ly w c H i j X) (e : Dm w j (ad c (Y - X))) : Ly w c H i j Y := by
  obtain ⟨hX, g, hg, e'⟩ := h
  rw [ad_sub'] at e
  refine ⟨by simpa using (e.mono hij).add hX, g, hg, ?_⟩
  have := e'.sub e
  rwa [sub_sub_sub_cancel_right] at this

end Ly

/-- Successive approximation. -/
theorem mem_clo_of_ly {Q : ℤ} (G : Ls w c Q) (hQ : 0 ≤ Q) (hc : IsSemisimple c)
    (hH : H ≤ autGroup c) {P : (Mat D L)ˣ → Prop} {R : Vec D L → Prop}
    (hP : ∀ h ∈ H, ∀ g, P g → P (h⁻¹ * g))
    (hR : ∀ g, P g → ∀ K : ℤ, ∃ Y, R Y ∧ Dv w K (Y - lproj c ((g : Mat D L) - 1)))
    {m : ℤ} (hm : 3 * Q + 1 ≤ m)
    (hl : ∀ I : ℤ, m - Q ≤ I → ∀ Y, R Y → Dv w I Y →
      ∃ h ∈ H, Cg w 1 h ∧ Dm w (I + Q + 1) ((h : Mat D L) - 1 - ad c Y))
    {g : (Mat D L)ˣ} (hg : g ∈ autGroup c) (hgP : P g) (hgm : Cg w m g) : g ∈ clo w H := by
  have key : ∀ n : ℕ, ∃ h ∈ H, P (h⁻¹ * g) ∧ Cg w (m + n) (h⁻¹ * g) := fun n => by
    induction n with
    | zero => exact ⟨1, one_mem _, by simpa using hgP, by simpa using hgm⟩
    | succ n ih =>
      obtain ⟨h, hh, hp, e⟩ := ih
      set u := h⁻¹ * g
      have hu : u ∈ autGroup c := mul_mem (inv_mem (hH hh)) hg
      obtain ⟨Y, hY, eY⟩ := hR u hp (m + n + 1 + Q)
      have hY' : Dv w (m + n - Q) Y := by simpa using (eY.mono (by omega)).add (G.prj e)
      obtain ⟨h', hh', c', e'⟩ := hl _ (by omega) Y hY hY'
      refine ⟨h * h', mul_mem hh hh', by rw [show (h * h')⁻¹ * g = h'⁻¹ * u by simp [u, mul_assoc]]; exact hP h' hh' _ hp, ?_⟩
      rw [show (h * h')⁻¹ * g = h'⁻¹ * u by simp [u, mul_assoc]]
      have h3 := ((G.dfc hu e hc).mono (j := m + n + 1) (by omega)).sub
        ((G.adm eY).mono (j := m + n + 1) (by omega))
      rw [ad_sub', sub_sub_sub_cancel_right] at h3
      have h4 := (c'.ig le_rfl).2.mul' (h3.sub (e'.mono (by omega))) (l := m + n + 1) (by omega)
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, mul_sub, Units.inv_mul] at h4
      exact Cg.mono h4 (by push_cast; omega)
  rw [mem_clo]; intro K
  obtain ⟨h, hh, -, e⟩ := key K
  refine ⟨h, hh, ?_⟩
  have hg0 : Dm w 0 (g : Mat D L) := hgm.dm (by omega)
  have := hg0.mul' (e.inv (by omega)) (l := K) (by omega)
  rwa [mul_sub, mul_one, ← Units.val_mul, show g * (h⁻¹ * g)⁻¹ = h by group] at this

/-- Exact depth `m`. -/
def Ex (w : Pm L) (m : ℤ) (b : (Mat D L)ˣ) : Prop := Cg w m b ∧ ¬ Cg w (m + 1) b

theorem Ex.step {m : ℤ} {b : (Mat D L)ˣ} (h : Ex w m b) (hm : ord w (rc w : L) + 1 ≤ m) :
    Ex w (m + ord w (rc w : L)) (b ^ rc w) := by
  have he := ord_rc_pos w
  obtain ⟨h1, h2⟩ := h
  unfold Ex Cg at *
  rw [Units.val_pow_eq_pow_val]
  have e := pow_sub_one h1 (by omega) (rc w)
  rw [← Nat.cast_smul_eq_nsmul L] at e
  refine ⟨?_, fun h => h2 ?_⟩
  · have := (e.mono (j := m + ord w (rc w : L)) (by omega)).add
      (Dm.smul' (dp_self w (rc w : L)) h1 (l := m + ord w (rc w : L)) (by omega))
    rwa [sub_add_cancel] at this
  · have := h.sub (e.mono (by omega))
    rw [sub_sub_cancel, dm_smul_iff (rc_ne w)] at this
    exact this.mono (by omega)

end Loss

/-! ### Openness -/

section Open
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

/-- The vectors over `k` in a layer. -/
def lyK (w : Pm L) (c : Bracket D L) (H : Subgroup (Mat D L)ˣ) {i j : ℤ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ i + i) : AddSubgroup (Vec D k) where
  carrier := {z | Ly w c H i j (upv L z)}
  zero_mem' := by rw [Set.mem_setOf_eq, map_zero]; exact Ly.zero
  add_mem' h h' := by rw [Set.mem_setOf_eq, map_add]; exact Ly.add hij hj h h'
  neg_mem' h := by rw [Set.mem_setOf_eq, map_neg]; exact Ly.neg hi hij hj h

/-- Fixed by the decomposition group. -/
def Fm (w : Pm L) (g : (Mat D L)ˣ) : Prop := ∀ σ ∈ dec k w, gl σ g = g

theorem Fm.mul {w : Pm L} {g h : (Mat D L)ˣ} (hg : Fm (k := k) w g) (hh : Fm (k := k) w h) :
    Fm (k := k) w (g * h) := fun σ hσ => by rw [map_mul, hg σ hσ, hh σ hσ]

theorem Fm.inv {w : Pm L} {g : (Mat D L)ˣ} (hg : Fm (k := k) w g) : Fm (k := k) w g⁻¹ :=
  fun σ hσ => by rw [map_inv, hg σ hσ]

theorem fm_up (w : Pm L) (g : (Mat D k)ˣ) : Fm (k := k) w (up L g) := fun σ _ => gl_up σ g

theorem fx_lproj {w : Pm L} {c : Bracket D k} (hc : IsSemisimple c) {g : (Mat D L)ˣ}
    (hg : Fm (k := k) w g) :
    Fx (k := k) w (lproj (c.map (algebraMap k L)) ((g : Mat D L) - 1)) := fun σ hσ => by
  have := lproj_map (isSemisimple_map (algebraMap k L) hc) (σ.toRingEquiv : L →+* L)
    ((g : Mat D L) - 1)
  rw [gal_bracket σ c, Matrix.map_sub _ (map_sub _),
    show (g : Mat D L).map (σ.toRingEquiv : L →+* L) = g from congrArg Units.val (hg σ hσ),
    Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

variable {w : Pm L} {c : Bracket D k} {H H' : Subgroup (Mat D k)ˣ} {F : Finset (Mat D k)ˣ}
  {M : ℕ} {Q : ℤ}

/-- The data for openness. -/
structure Op (w : Pm L) (c : Bracket D k) (H H' : Subgroup (Mat D k)ˣ)
    (F : Finset (Mat D k)ˣ) (M : ℕ) (Q : ℤ) : Prop where
  ls : Ls w (c.map (algebraMap k L)) Q
  ss : IsSemisimple c
  pos : 0 < M
  unit : ord w (M : L) ≤ Q
  ram : ord w (rc w : L) ≤ Q
  le : H ≤ autGroup c
  le' : H' ≤ autGroup c
  aut : ∀ g ∈ F, g ∈ autGroup c ∧ Dm w (-Q) (up L g : Mat D L) ∧
    Dm w (-Q) (((up L g)⁻¹ : (Mat D L)ˣ) : Mat D L) ∧ ∀ h ∈ H', g * h * g⁻¹ ∈ H
  span : ∀ (Λ : AddSubgroup (Vec D k)) (x : Vec D k),
    (∀ g ∈ F, (g : Mat D k) *ᵥ x ∈ Λ) → ∀ A ∈ intMat k D, M • (A *ᵥ x) ∈ Λ

namespace Op
variable (O : Op w c H H' F M Q)
include O

theorem one_le : 1 ≤ Q := (ord_rc_pos w).trans O.ram

/-- An element of exact depth `m` fills a layer. -/
theorem fill {b : (Mat D k)ˣ} (hb : b ∈ H') {m : ℤ} (hm : 20 * Q ≤ m) (hx : Ex w m (up L b))
    {Y : Vec D k} (hY : Dv w (m + 2 * Q) (upv L Y)) :
    Ly w (c.map (algebraMap k L)) (H.map (up L)) (m - 4 * Q) (2 * m - 8 * Q) (upv L Y) := by
  classical
  have hQ := O.one_le
  set c' := c.map (algebraMap k L)
  obtain ⟨hc1, hc2⟩ := hx
  have hd := O.ls.dfc (g := (up L b : Mat D L)) (preserves_map (algebraMap k L) (O.le' hb)) hc1
    (isSemisimple_map _ O.ss)
  set x := lproj c ((b : Mat D k) - 1)
  have hxe : upv L x = lproj c' ((up L b : Mat D L) - 1) := by
    rw [upv_apply, ← lproj_map O.ss, map_sub_one]; rfl
  rw [← hxe] at hd
  have hxv : Dv w (m - Q) (upv L x) := hxe ▸ O.ls.prj hc1
  have hnx : ¬ Dv w (m + Q + 1) (upv L x) := fun h => hc2 (by
    have := (hd.mono (j := m + 1) (by omega)).add ((O.ls.adm h).mono (j := m + 1) (by omega))
    rwa [sub_add_cancel] at this)
  obtain ⟨a, ha⟩ := not_forall.1 hnx
  change ¬ Dp w _ (algebraMap k L (x a)) at ha
  have ha0 : x a ≠ 0 := fun e => ha (by rw [e, map_zero]; exact dp_zero w _)
  have ha0' : algebraMap k L (x a) ≠ 0 := (map_ne_zero _).2 ha0
  have hxa : ord w (algebraMap k L (x a)) ≤ m + Q := by rw [dp_iff ha0'] at ha; omega
  have hM : (M : k) ≠ 0 := Nat.cast_ne_zero.2 O.pos.ne'
  have hM' : (M : L) ≠ 0 := Nat.cast_ne_zero.2 O.pos.ne'
  set t : k := M * x a with ht
  have ht0 : t ≠ 0 := mul_ne_zero hM ha0
  have ht0' : algebraMap k L t ≠ 0 := (map_ne_zero _).2 ht0
  have hto : ord w (algebraMap k L t) ≤ m + 2 * Q := by
    rw [ht, map_mul, map_natCast, ord_mul hM' ha0']; have := O.unit; omega
  have h1 : ∀ d, ∃ θ : 𝓞 k, Dp w (2 * m) (algebraMap k L (t⁻¹ * Y d - θ)) := fun d =>
    exists_apx_int' (by
      rw [map_mul, map_inv₀, dp_mul_iff (inv_ne_zero ht0'), ord_inv ht0']
      exact (hY d).mono (by omega)) _
  choose θ hθ using h1
  let A : Mat D k := Matrix.of fun d e => if e = a then (θ d : k) else 0
  have hA : A ∈ intMat k D := mem_intMat.2 fun d e => by
    simp only [A, of_apply]; split_ifs
    exacts [(θ d).isIntegral_coe, isIntegral_zero]
  have hAx : ∀ d, (A *ᵥ x) d = θ d * x a := fun d => by simp [A, mulVec, dotProduct]
  have hij : m - 4 * Q ≤ 2 * m - 8 * Q := by omega
  have h2 : Ly w c' (H.map (up L)) (m - 4 * Q) (2 * m - 8 * Q) (upv L (M • (A *ᵥ x))) :=
    O.span (lyK w c' _ (by omega) hij (by omega)) x (fun g hg => by
      obtain ⟨g1, g2, g3, g4⟩ := O.aut g hg
      have g1' : PreservesBracket c' (up L g : Mat D L) := preserves_map _ g1
      change Ly w c' _ _ _ (upv L _)
      rw [show upv L ((g : Mat D k) *ᵥ x) = (up L g : Mat D L) *ᵥ upv L x from
        (map_mulVec' _ _ _).symm, Ly, ad_mulVec_cju g1']
      refine ⟨(dm_cju' g2 g3 (O.ls.adm hxv)).mono (by omega), _,
        ⟨_, g4 b hb, by rw [map_mul, map_mul, map_inv]⟩, ?_⟩
      have := (dm_cju' g2 g3 hd).mono (j := 2 * m - 8 * Q) (by omega)
      rwa [cju_sub, cju_sub, cju_one] at this) A hA
  refine Ly.congr hij h2 ((O.ls.adm (i := 2 * m - 7 * Q) fun d => ?_).mono (by omega))
  have := (dp_self w (algebraMap k L t)).mul' (hθ d) (l := 2 * m - 7 * Q) (by
    rw [ht, map_mul, map_natCast, ord_mul hM' ha0']
    have := ord_nat_nonneg w O.pos.ne'
    have := (dp_iff ha0').1 (hxv a); omega)
  rw [← map_mul, mul_sub, mul_inv_cancel_left₀ ht0, map_sub] at this
  have e : (M • (A *ᵥ x)) d = t * θ d := by
    rw [Pi.smul_apply, hAx, nsmul_eq_mul, ht]; ring
  change Dp w _ (algebraMap k L (Y d) - algebraMap k L ((M • (A *ᵥ x)) d))
  rwa [e]

/-- Seeds at all levels. -/
theorem exists_level {b : (Mat D k)ˣ} (hb : b ∈ H') {m : ℤ} (hm : Q + 1 ≤ m)
    (hx : Ex w m (up L b)) (d : ℕ) :
    ∃ b' ∈ H', ∃ m', m + d ≤ m' ∧ m' ≤ m + d + Q ∧ Ex w m' (up L b') := by
  induction d with
  | zero => exact ⟨b, hb, m, by omega, by have := O.one_le; omega, hx⟩
  | succ d ih =>
    obtain ⟨b', hb', m', h1, h2, h3⟩ := ih
    by_cases h : m + d + 1 ≤ m'
    · exact ⟨b', hb', m', by omega, by omega, h3⟩
    · have := ord_rc_pos w; have := O.ram
      exact ⟨b' ^ rc w, pow_mem hb' _, m' + ord w (rc w : L), by push_cast; omega, by push_cast; omega,
        by rw [map_pow]; exact h3.step (by omega)⟩

theorem exists_open {b : (Mat D k)ˣ} (hb : b ∈ H') (hb1 : b ≠ 1)
    (h2 : Cg w (20 * Q) (up L b)) :
    ∃ m : ℤ, ∀ g ∈ autGroup (c.map (algebraMap k L)), Fm (k := k) w g → Cg w m g →
      g ∈ clo w (H.map (up L)) := by
  have hQ := O.one_le
  have hne : (up L b : Mat D L) - 1 ≠ 0 := fun e => hb1 (bc_inj (algebraMap k L)
    (Units.ext (by rw [map_one]; exact sub_eq_zero.1 e)))
  obtain ⟨p, q, hpq, hm⟩ := exists_exact_m w hne
  set m := ord w (((up L b : Mat D L) - 1) p q)
  have hm2 : 20 * Q ≤ m := (dp_iff hpq).1 (h2 p q)
  have hx : Ex w m (up L b) := ⟨hm, fun h => by have := (dp_iff hpq).1 (h p q); omega⟩
  refine ⟨m + 4 * Q, fun g hg hf hgm => mem_clo_of_ly O.ls (by omega) (isSemisimple_map _ O.ss)
    (P := Fm (k := k) w) (R := fun Y => ∃ Y' : Vec D k, upv L Y' = Y) ?_ ?_ ?_ (by omega) ?_ hg hf hgm⟩
  · rintro _ ⟨h, hh, rfl⟩; exact preserves_map _ (O.le hh)
  · rintro _ ⟨h, -, rfl⟩ g hg; exact (fm_up w h).inv.mul hg
  · intro g hg K
    obtain ⟨x, hx⟩ := exists_apx_fx (fx_lproj O.ss hg) K
    exact ⟨_, ⟨x, rfl⟩, hx⟩
  · rintro I hI _ ⟨Y, rfl⟩ hY
    obtain ⟨b', hb', m', h1, h3, h4⟩ := O.exists_level hb (by omega) hx (I - 3 * Q - m).toNat
    rw [Int.toNat_of_nonneg (by omega)] at h1 h3
    have hl := O.fill hb' (by omega) h4 (hY.mono (j := m' + 2 * Q) (by omega))
    obtain ⟨hY', h, hh, e⟩ := hl
    exact ⟨h, hh, (Ly.cg (by omega) hY' e).mono (by omega), e.mono (by omega)⟩

end Op

/-- **Openness.** -/
theorem exists_opn (hc : IsSemisimple c) (hM : 0 < M) (hH : H ≤ autGroup c)
    (hH' : H' ≤ autGroup c) (hF : ∀ g ∈ F, g ∈ autGroup c ∧ ∀ h ∈ H', g * h * g⁻¹ ∈ H)
    (hs : ∀ (Λ : AddSubgroup (Vec D k)) (x : Vec D k),
      (∀ g ∈ F, (g : Mat D k) *ᵥ x ∈ Λ) → ∀ A ∈ intMat k D, M • (A *ᵥ x) ∈ Λ) :
    ∃ m₀ : ℕ, ∀ b ∈ H', b ≠ 1 → Cg w m₀ (up L b) →
      ∃ m : ℤ, ∀ g ∈ autGroup (c.map (algebraMap k L)), Fm (k := k) w g → Cg w m g →
        g ∈ clo w (H.map (up L)) := by
  obtain ⟨q, hq⟩ := exists_ls w (c.map (algebraMap k L))
  obtain ⟨l, hl⟩ := exists_bdm fun p : F × Bool =>
    if p.2 then (up L (p.1 : (Mat D k)ˣ) : Mat D L)
    else (((up L (p.1 : (Mat D k)ˣ))⁻¹ : (Mat D L)ˣ) : Mat D L)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = q + l + ord w (M : L) + ord w (rc w : L) :=
    ⟨_, Int.toNat_of_nonneg (by have := ord_nat_nonneg w hM.ne'; have := ord_rc_pos w; omega)⟩
  have := ord_nat_nonneg w hM.ne'; have := ord_rc_pos w
  have O : Op w c H H' F M Q := ⟨hq _ (by omega), hc, hM, by omega, by omega, hH, hH',
    fun g hg => ⟨(hF g hg).1, Dm.mono (by simpa using hl w (⟨g, hg⟩, true)) (by omega),
      Dm.mono (by simpa using hl w (⟨g, hg⟩, false)) (by omega), (hF g hg).2⟩, hs⟩
  exact ⟨20 * Q, fun b hb hb1 h => O.exists_open hb hb1 (by exact_mod_cast h)⟩

end Open

end

end Shared.Exp
