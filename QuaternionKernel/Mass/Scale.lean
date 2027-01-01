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

public import QuaternionKernel.Mass.Cong
public import QuaternionKernel.Mass.Asymp
public import QuaternionKernel.Crit.Defs

/-!
# The scale `Sz(T, j)` and the density `(w_T(j)/n(j)) om_T`

`Walk` is the abstract input of the assembly: for large `T` a choice of `A` and of windows
such that `Nm(A) ∏ exp(e_w R_w/2)` grows exponentially and the density is at least a
negative power of `T` divided by its square. `exists_walk` builds it from Lemma 11 and the
windows of Lemma 12, for any number of trees and of hyperbolic factors.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real Filter NumberField InfinitePlace Ideal Finset

variable {K : Type} [Field K] [NumberField K]

/-- `∏_w exp(e_w R_w / 2)`. -/
noncomputable def archOf (cfg : InfinitePlace K → Option ℝ) : ℝ :=
  ∏ w, scaleOf (cfg w) ^ mult w

theorem archOf_pos (cfg : InfinitePlace K → Option ℝ) : 0 < archOf cfg :=
  prod_pos fun _ _ => pow_pos (scaleOf_pos _) _

/-- One choice of `A` and of the windows at time `T`. -/
structure Pick (P : Pls K) {J : Type} (ok : ℕ → J → 𝓞 K → (InfinitePlace K → Option ℝ) → Prop)
    (dens : ℕ → J → ℝ) (G : Growth) (κ : ℝ) (s : ℕ) (T : ℕ) where
  j : J
  A : 𝓞 K
  cfg : InfinitePlace K → Option ℝ
  ok_j : ok T j A cfg
  A_ne : A ≠ 0
  A_supp : ∀ v : Pl K, A ∈ v.asIdeal → v ∈ P.Sf
  A_deep : ∀ v ∈ P.Sf, A ∈ v.asIdeal ^ depth v
  large : ∀ w R, cfg w = some R → 20 ≤ R
  real : ∀ w, cfg w = none → IsReal w
  growth : G.Holds T (nm (A : K) * archOf cfg)
  dens_ge : κ / ((T : ℝ) ^ s * (nm (A : K) * archOf cfg) ^ 2) ≤ dens T j

/-- The input from Lemmas 11 and 12. -/
structure Walk (P : Pls K) {J : Type}
    (ok : ℕ → J → 𝓞 K → (InfinitePlace K → Option ℝ) → Prop) (dens : ℕ → J → ℝ) where
  G : Growth
  κ : ℝ
  s : ℕ
  κ_pos : 0 < κ
  pick : ∀ᶠ T in atTop, Nonempty (Pick P ok dens G κ s T)

/-! ### The concrete scale -/

/-- `Nm(p)`. -/
noncomputable abbrev qp (v : Pl K) : ℕ := absNorm v.asIdeal

/-- `w_T(j)`. -/
noncomputable def treeLaw (Sf : Finset (Pl K)) (T : ℕ) (j : Sf → ℕ) : ℝ :=
  Crit.prodLaw (fun i : Sf => qp i.1) T j

/-- `w_T(j) / n(j)`. -/
noncomputable def treeDens (Sf : Finset (Pl K)) (T : ℕ) (j : Sf → ℕ) : ℝ :=
  treeLaw Sf T j / ∏ i : Sf, (Crit.sphereSize (qp i.1) (j i) : ℝ)

/-- `(A) = ∏_i p_i ^ (j_i + 2 ord_{p_i}(2))`. -/
def IsGen (Sf : Finset (Pl K)) (j : Sf → ℕ) (A : 𝓞 K) : Prop :=
  span {A} = ∏ i : Sf, i.1.asIdeal ^ (j i + 2 * ord i.1 2)

open Classical in
/-- The configuration attached to the windows `R`. -/
noncomputable def cfgOf (Om : InfinitePlace K → Prop) (R : InfinitePlace K → ℝ) :
    InfinitePlace K → Option ℝ := fun w => if Om w then none else some (R w)

theorem cfgOf_some {Om : InfinitePlace K → Prop} {R : InfinitePlace K → ℝ}
    {w : InfinitePlace K} (h : ¬ Om w) : cfgOf Om R w = some (R w) := by simp [cfgOf, h]

theorem cfgOf_none {Om : InfinitePlace K → Prop} {R : InfinitePlace K → ℝ}
    {w : InfinitePlace K} (h : Om w) : cfgOf Om R w = none := by simp [cfgOf, h]

theorem cfgOf_eq_some {Om : InfinitePlace K → Prop} {R : InfinitePlace K → ℝ}
    {w : InfinitePlace K} {r : ℝ} (h : cfgOf Om R w = some r) : ¬ Om w ∧ r = R w := by
  by_cases hw : Om w
  · rw [cfgOf_none hw] at h; cases h
  · rw [cfgOf_some hw] at h; exact ⟨hw, (Option.some.inj h).symm⟩

theorem cfgOf_eq_none {Om : InfinitePlace K → Prop} {R : InfinitePlace K → ℝ}
    {w : InfinitePlace K} (h : cfgOf Om R w = none) : Om w := by
  by_contra hw; rw [cfgOf_some hw] at h; cases h

open Classical in
/-- `∑_{w ∉ Om} e_w / 2`. -/
noncomputable def halfDim (Om : InfinitePlace K → Prop) : ℝ :=
  ∑ w, if Om w then 0 else (mult w : ℝ) / 2

theorem halfDim_nonneg (Om : InfinitePlace K → Prop) : 0 ≤ halfDim Om :=
  sum_nonneg fun w _ => by split_ifs <;> positivity

theorem halfDim_pos {Om : InfinitePlace K → Prop} {w : InfinitePlace K} (hw : ¬ Om w) :
    0 < halfDim Om := by
  classical
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun w => if Om w then 0 else (mult w : ℝ) / 2)
    (fun w _ => by split_ifs <;> positivity) (mem_univ w))
  simp only [hw, ite_false]
  have : 0 < mult w := mult_pos
  positivity

theorem archOf_eq (Om : InfinitePlace K → Prop) (R : InfinitePlace K → ℝ) :
    archOf (cfgOf Om R) = exp (∑ w, open Classical in
      if Om w then 0 else (mult w : ℝ) / 2 * R w) := by
  classical
  rw [archOf, exp_sum]
  refine prod_congr rfl fun w _ => ?_
  by_cases hw : Om w
  · simp [cfgOf_none hw, hw, scaleOf]
  · simp only [cfgOf_some hw, hw, ite_false, scaleOf, ← exp_nat_mul]
    ring_nf

theorem archOf_bounds {Om : InfinitePlace K → Prop} {R : InfinitePlace K → ℝ} {a b : ℝ}
    (h : ∀ w, ¬ Om w → a ≤ R w ∧ R w ≤ b) :
    exp (halfDim Om * a) ≤ archOf (cfgOf Om R) ∧ archOf (cfgOf Om R) ≤ exp (halfDim Om * b) := by
  classical
  rw [archOf_eq, halfDim, sum_mul, sum_mul, exp_le_exp, exp_le_exp]
  constructor <;> refine sum_le_sum fun w _ => ?_ <;> by_cases hw : Om w <;>
    simp only [hw, ite_true, ite_false, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h w hw).1 (by positivity)
  · exact mul_le_mul_of_nonneg_left (h w hw).2 (by positivity)

theorem sphereSize_bounds {q : ℕ} (hq : 1 ≤ q) (l : ℕ) :
    1 ≤ Crit.sphereSize q l ∧ Crit.sphereSize q l ≤ 2 * (q ^ l) ^ 2 := by
  unfold Crit.sphereSize
  split_ifs with hl
  · subst hl; simp
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    refine ⟨Nat.mul_pos (Nat.succ_pos _) (pow_pos hq _), ?_⟩
    rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega, pow_succ, pow_mul']
    calc (q + 1) * ((q ^ l) ^ 2 * q) ≤ (2 * q) * ((q ^ l) ^ 2 * q) := by gcongr; omega
      _ = _ := by rw [Nat.succ_eq_add_one]; ring

variable {Sf : Finset (Pl K)}

/-- `Nm(a_j)`. -/
noncomputable def na (j : Sf → ℕ) : ℝ := ∏ i : Sf, (qp i.1 : ℝ) ^ j i

/-- `∏_i q_i ^ (2 ord_{p_i} 2)`. -/
noncomputable def n2 (Sf : Finset (Pl K)) : ℝ := ∏ i : Sf, (qp i.1 : ℝ) ^ (2 * ord i.1 2)

theorem one_le_qp (v : Pl K) : (1 : ℝ) ≤ qp v := by
  exact_mod_cast (one_le_two.trans (two_le_absNorm v))

theorem one_le_na (j : Sf → ℕ) : 1 ≤ na j :=
  one_le_prod₀ fun _ _ => one_le_pow₀ (one_le_qp _)

theorem one_le_n2 (Sf : Finset (Pl K)) : 1 ≤ n2 Sf :=
  one_le_prod₀ fun _ _ => one_le_pow₀ (one_le_qp _)

theorem IsGen.nm_eq {j : Sf → ℕ} {A : 𝓞 K} (h : IsGen Sf j A) : nm (A : K) = na j * n2 Sf := by
  rw [nm_coe, h, map_prod, na, n2, ← prod_mul_distrib, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

theorem IsGen.eq_ppow [DecidableEq (Pl K)] {j : Sf → ℕ} {A : 𝓞 K} (h : IsGen Sf j A) :
    span {A} = ppow Sf fun v => if hv : v ∈ Sf then j ⟨v, hv⟩ + 2 * ord v 2 else 0 := by
  rw [h, ppow, ← prod_coe_sort Sf]
  exact prod_congr rfl fun i _ => by simp [i.2]

theorem IsGen.ne_zero {j : Sf → ℕ} {A : 𝓞 K} (h : IsGen Sf j A) : A ≠ 0 := by
  classical
  rintro rfl
  exact ppow_ne_bot _ _ (by simpa using h.eq_ppow.symm)

theorem treeDens_ge (T : ℕ) (j : Sf → ℕ) {w : ℝ} (hw : 0 ≤ w)
    (h : w ≤ treeLaw Sf T j) :
    w / (2 ^ Sf.card * na j ^ 2) ≤ treeDens Sf T j := by
  have hb := fun i : Sf => sphereSize_bounds (q := qp i.1)
    (one_le_two.trans (two_le_absNorm i.1)) (j i)
  refine div_le_div₀ (hw.trans h) h (prod_pos fun i _ => by exact_mod_cast (hb i).1) ?_
  calc ∏ i : Sf, (Crit.sphereSize (qp i.1) (j i) : ℝ)
      ≤ ∏ i : Sf, (2 * ((qp i.1 : ℝ) ^ j i) ^ 2) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by exact_mod_cast (hb i).2
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, prod_pow, na]

/-- Lemma 11 in abstract form, for the tree density `td`. -/
structure FarIn (Sf : Finset (Pl K)) (td : ℕ → (Sf → ℕ) → ℝ) where
  c : ℝ
  s : ℕ
  a : ℝ
  θ : ℝ
  U : ℝ
  c_pos : 0 < c
  a_pos : 0 < a
  θ_pos : 0 < θ
  U_nonneg : 0 ≤ U
  far : ∀ᶠ T : ℕ in atTop, ∃ (j : Sf → ℕ) (A : 𝓞 K), IsGen Sf j A ∧
    c / ((T : ℝ) ^ s * na j ^ 2) ≤ td T j ∧
    (∀ i, a * exp (θ * T) ≤ (qp i.1 : ℝ) ^ j i) ∧
    na j ≤ exp (U * T)

/-- Lemma 11 at a tree clock `clock T` with `T ≤ clock T ≤ b (T + 1)`, from any form of
Lemma 11 for the weight `w_t(j)`. -/
theorem nonempty_farIn (Sf : Finset (Pl K)) (clock : ℕ → ℕ) {b : ℕ}
    (hclock : ∀ T, T ≤ clock T ∧ clock T ≤ b * (T + 1)) {c a θ : ℝ} (s : ℕ)
    (hc : 0 < c) (ha : 0 < a) (hθ : 0 < θ)
    (hfar : ∀ᶠ t : ℕ in atTop, ∃ (j : Sf → ℕ) (A : 𝓞 K), IsGen Sf j A ∧
      c / ((t : ℝ) + 1) ^ s ≤ treeLaw Sf t j ∧
      ∀ i, j i ≤ t ∧ a * exp (θ * t) ≤ (qp i.1 : ℝ) ^ j i) :
    Nonempty (FarIn Sf fun T => treeDens Sf (clock T)) := by
  set Q : ℝ := ∏ i : Sf, (qp i.1 : ℝ) with hQ
  have hQ1 : 1 ≤ Q := one_le_prod₀ fun _ _ => one_le_qp _
  have hlQ := log_nonneg hQ1
  have htend : Tendsto clock atTop atTop :=
    tendsto_atTop_mono (fun T => (hclock T).1) tendsto_id
  refine ⟨⟨c / ((2 * b + 1) ^ s * 2 ^ Sf.card), s, a, θ, 2 * b * log Q, by positivity, ha, hθ,
    by positivity, ?_⟩⟩
  filter_upwards [htend.eventually hfar, eventually_ge_atTop 1] with T ⟨j, A, hA, hj, hji⟩ hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hcl : (clock T : ℝ) ≤ 2 * b * T := by
    have : clock T ≤ 2 * b * T := (hclock T).2.trans (by nlinarith)
    exact_mod_cast this
  refine ⟨j, A, hA, le_trans ?_ (treeDens_ge _ j (by positivity) hj), fun i => le_trans ?_
    (hji i).2, ?_⟩
  · calc _ = c / ((2 * b + 1) * (T : ℝ)) ^ s / (2 ^ Sf.card * na j ^ 2) := by
          rw [mul_pow  _ (T : ℝ)]; ring
      _ ≤ _ := by gcongr; linarith
  · have : (T : ℝ) ≤ clock T := by exact_mod_cast (hclock T).1
    gcongr
  · calc na j ≤ Q ^ clock T := by
          rw [hQ, ← prod_pow]
          exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_right₀ (one_le_qp _) (hji i).1
      _ = exp (clock T * log Q) := by rw [exp_nat_mul, exp_log (by linarith)]
      _ ≤ exp (2 * b * T * log Q) := by gcongr
      _ = _ := by ring_nf

/-- The admissible choices at time `T`. -/
def WalkOK (Sf : Finset (Pl K)) (Om : InfinitePlace K → Prop) (R : ℕ → InfinitePlace K → ℝ)
    (T : ℕ) (j : Sf → ℕ) (A : 𝓞 K) (cfg : InfinitePlace K → Option ℝ) : Prop :=
  IsGen Sf j A ∧ (∀ i, 1 ≤ j i) ∧ cfg = cfgOf Om (R T)

/-- **The concrete walk.** `R T w` are the windows of Lemma 12 and `om T` the archimedean
density, at least `c₃ / (T^s ∏ exp(e_w R_w))`. -/
theorem exists_walk (P : Pls K) {td : ℕ → (P.Sf → ℕ) → ℝ} (Fi : FarIn P.Sf td)
    (Om : InfinitePlace K → Prop)
    (hOm : ∀ w, Om w → IsReal w) (hne : P.Sf.Nonempty ∨ ∃ w, ¬ Om w)
    (R : ℕ → InfinitePlace K → ℝ) (om : ℕ → ℝ) {c₂ C c₃ : ℝ} (s : ℕ)
    (hc₂ : 0 < c₂) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hR : ∀ᶠ T : ℕ in atTop, (∀ w, ¬ Om w → c₂ * T ≤ R T w ∧ R T w ≤ C * T) ∧
      c₃ / ((T : ℝ) ^ s * archOf (cfgOf Om (R T)) ^ 2) ≤ om T) :
    Nonempty (Walk P (WalkOK P.Sf Om R) fun T j => td T j * om T) := by
  classical
  obtain ⟨c, m, a₀, θ, U, hc, ha0, hθ0, hU, hfar⟩ := Fi
  set n := Fintype.card P.Sf with hn
  set Q : ℝ := ∏ i : P.Sf, (qp i.1 : ℝ) with hQ
  have hD := halfDim_nonneg Om
  have hb : 0 < n * θ + halfDim Om * c₂ := by
    rcases hne with ⟨v, hv⟩ | ⟨w, hw⟩
    · have : 0 < n := Fintype.card_pos_iff.2 ⟨⟨v, hv⟩⟩
      positivity
    · have := halfDim_pos hw; positivity
  have h2 := one_le_n2 P.Sf
  let G : Growth := ⟨a₀ ^ n, n * θ + halfDim Om * c₂, U + halfDim Om * C + n2 P.Sf,
    by positivity, hb, by positivity⟩
  refine ⟨⟨G, c * c₃, m + s, by positivity, ?_⟩⟩
  filter_upwards [hR, hfar, eventually_ge_atTop 1, eventually_pow_le_exp ha0 hθ0 (Q + 1) 0,
    eventually_le_cast (20 / c₂)] with T ⟨hRT, hom⟩ ⟨j, A, hgen, hd, hji, hup⟩ hT1 h5 h20
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  rw [pow_zero, mul_one] at h5
  have hj2 : ∀ i, 2 ≤ j i := fun i => by
    have hqi : (qp i.1 : ℝ) ≤ Q := by
      rw [hQ, ← mul_prod_erase _ _ (mem_univ i)]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun _ _ => one_le_qp _)
    have := h5.trans (hji i)
    by_contra hlt
    have : (qp i.1 : ℝ) ^ j i ≤ (qp i.1 : ℝ) ^ 1 :=
      pow_le_pow_right₀ (one_le_qp _) (by omega)
    linarith
  have hA := hgen.ne_zero
  have hA' := hgen.eq_ppow
  obtain ⟨ar1, ar2⟩ := archOf_bounds hRT
  set ar := archOf (cfgOf Om (R T)) with har
  have har0 : 0 < ar := archOf_pos _
  have hna := one_le_na j
  have hAar : nm (A : K) * ar = na j * n2 P.Sf * ar := by rw [hgen.nm_eq]
  have hge : na j * ar ≤ nm (A : K) * ar := by
    rw [hAar]; gcongr; exact le_mul_of_one_le_right (by linarith) h2
  refine ⟨⟨j, A, cfgOf Om (R T), ⟨hgen, fun i => one_le_two.trans (hj2 i), rfl⟩, hA,
    fun v hv => not_not.1 fun hn => notMem_of_span_eq hA' hn hv, fun v hv => ?_,
    fun w r hr => ?_, fun w hw => hOm w (cfgOf_eq_none hw), ⟨?_, ?_⟩, ?_⟩⟩
  · rw [mem_pow_iff_ord hA, ord_of_span_eq hA' hv, depth]
    simpa [hv] using Nat.add_le_add_right (hj2 ⟨v, hv⟩) (2 * ord v 2) |>.trans_eq' (by ring)
  · obtain ⟨hw, rfl⟩ := cfgOf_eq_some hr
    rw [div_le_iff₀' hc₂] at h20
    exact h20.trans (hRT w hw).1
  · refine le_trans ?_ hge
    have : (a₀ * exp (θ * T)) ^ n ≤ na j := by
      rw [hn, ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hji i
    calc a₀ ^ n * exp ((n * θ + halfDim Om * c₂) * T)
        = (a₀ * exp (θ * T)) ^ n * exp (halfDim Om * (c₂ * T)) := by
          rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf
      _ ≤ _ := mul_le_mul this ar1 (exp_pos _).le (by linarith)
  · have h2e : n2 P.Sf ≤ exp (n2 P.Sf * T) := by
      have := add_one_le_exp (n2 P.Sf * T)
      nlinarith
    rw [hAar]
    calc na j * n2 P.Sf * ar ≤ exp (U * T) * exp (n2 P.Sf * T) * exp (halfDim Om * (C * T)) := by
          gcongr
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; simp only [G]; ring
  · calc c * c₃ / ((T : ℝ) ^ (m + s) * (nm (A : K) * ar) ^ 2)
        ≤ c * c₃ / ((T : ℝ) ^ (m + s) * (na j * ar) ^ 2) := by gcongr
      _ = c / ((T : ℝ) ^ m * na j ^ 2) * (c₃ / ((T : ℝ) ^ s * ar ^ 2)) := by
          rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul hd hom (by positivity) (le_trans (by positivity) hd)

end QuaternionKernel.Mass
