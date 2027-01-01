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

-- The lemmas `nu_sandwich`, `nu_diag`, `nu_root` and `nu_eq_zero` on the Mautner phenomenon are adapted from
-- github.com/constantterm/gln (commit 9924a353, Apache-2.0),
-- file GaussianModel/SteinbergRankThree/ArithmeticGroup/HoweMoore/RootGroupsMautner.lean.
-- Changes: matrices of any size `n` over `ℝ`, renamed lemmas, and a longer case analysis.

public import OddDegreeKernel.Shell.Haar

/-! # `SLₙ(ℝ)`: topology, transvections, diagonal elements and the Mautner phenomenon -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open Filter Topology Finset Matrix
open Matrix.SpecialLinearGroup (transvection transvection_add transvection_inv
  transvection_coeff_zero diag2n diag2n_coe diagonal_transvection_induction')

/-- `SLₙ(ℝ)`. -/
abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ

/-- Real `n × n` matrices. -/
abbrev MR (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- The matrix of `g`. -/
abbrev mt (g : SL n) : MR n := g.1

theorem sl_ext {g h : SL n} (H : mt g = mt h) : g = h := Subtype.ext H
@[simp] theorem mt_mul (g h : SL n) : mt (g * h) = mt g * mt h := rfl
@[simp] theorem mt_one : mt (1 : SL n) = 1 := rfl
@[simp] theorem mt_inv_mul (g : SL n) : mt g⁻¹ * mt g = 1 := by rw [← mt_mul]; simp
@[simp] theorem mt_mul_inv (g : SL n) : mt g * mt g⁻¹ = 1 := by rw [← mt_mul]; simp
theorem det_mt (g : SL n) : (mt g).det = 1 := g.2

theorem mt_inv_eq {g : SL n} {A : MR n} (h : mt g * A = 1) : mt g⁻¹ = A := by
  rw [← one_mul A, ← mt_inv_mul g, mul_assoc, h, mul_one]

theorem cont_mt : Continuous (mt (n := n)) := continuous_subtype_val

theorem cont_ent (i j : Fin n) : Continuous fun g : SL n ↦ mt g i j :=
  (cont_mt.matrix_elem i j)

theorem cont_mk {X : Type*} [TopologicalSpace X] {f : X → SL n}
    (h : Continuous fun x ↦ mt (f x)) : Continuous f := continuous_induced_rng.2 h

/-! ### Transvections -/

/-- The transvection `1 + c E_ij`. -/
abbrev tv {i j : Fin n} (h : i ≠ j) (c : ℝ) : SL n := transvection h c

theorem mt_tv {i j : Fin n} (h : i ≠ j) (c : ℝ) : mt (tv h c) = 1 + single i j c := rfl

theorem tv_apply {i j : Fin n} (h : i ≠ j) (c : ℝ) (a b : Fin n) :
    mt (tv h c) a b = (if a = b then 1 else 0) + if i = a ∧ j = b then c else 0 := by
  simp [mt_tv, Matrix.one_apply, single_apply]

theorem tv_add {i j : Fin n} (h : i ≠ j) (c d : ℝ) : tv h (c + d) = tv h c * tv h d :=
  transvection_add h c d

theorem tv_inv {i j : Fin n} (h : i ≠ j) (c : ℝ) : (tv h c)⁻¹ = tv h (-c) := transvection_inv h c

theorem tv_zero {i j : Fin n} (h : i ≠ j) : tv h 0 = 1 := transvection_coeff_zero h

theorem tv_nsmul {i j : Fin n} (h : i ≠ j) (c : ℝ) (k : ℕ) : tv h (k * c) = tv h c ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← ih, ← tv_add]; congr 1; push_cast; ring

/-- `[x_ij(c), x_jk(d)] = x_ik(cd)`. -/
theorem tv_comm {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : ℝ) :
    tv hij c * tv hjk d = tv hik (c * d) * (tv hjk d * tv hij c) := by
  apply sl_ext
  simp only [mt_mul, mt_tv, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hik,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hjk, add_zero]
  abel

theorem tv_commute {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (h1 : j ≠ k) (h2 : l ≠ i)
    (c d : ℝ) : Commute (tv hij c) (tv hkl d) := by
  apply sl_ext
  simp [mt_tv, mul_add, add_mul, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, add_right_comm]

theorem cont_tv {i j : Fin n} (h : i ≠ j) : Continuous (tv h) :=
  cont_mk (f := tv h) (continuous_const.add (continuous_matrix fun a b ↦ by
    change Continuous fun c : ℝ ↦ Matrix.single i j c a b
    simp only [Matrix.single_apply]
    split_ifs
    exacts [continuous_id, continuous_const]))

theorem tendsto_tv {i j : Fin n} (h : i ≠ j) : Tendsto (tv h) (𝓝 (0 : ℝ)) (𝓝 1) :=
  (cont_tv h).tendsto' _ _ (tv_zero h)

/-! ### Diagonal elements -/

/-- The diagonal element with entries `d`, when their product is one. -/
def dg (d : Fin n → ℝ) (h : ∏ i, d i = 1) : SL n := ⟨diagonal d, by rwa [det_diagonal]⟩

/-- The diagonal element with entries `d`, when their product is one. -/
def dgm (d : Fin n → ℝ) : SL n := if h : ∏ i, d i = 1 then dg d h else 1

theorem mt_dgm {d : Fin n → ℝ} (h : ∏ i, d i = 1) : mt (dgm d) = diagonal d := by
  rw [dgm, dif_pos h]; rfl

/-- `g` is diagonal with entries `d`. -/
def IsDg (g : SL n) (d : Fin n → ℝ) : Prop := mt g = diagonal d

theorem isDg_dgm {d : Fin n → ℝ} (h : ∏ i, d i = 1) : IsDg (dgm d) d := mt_dgm h

namespace IsDg
variable {g : SL n} {d : Fin n → ℝ}

theorem prod (hg : IsDg g d) : ∏ i, d i = 1 := by rw [← det_diagonal, ← hg, det_mt]

theorem ne (hg : IsDg g d) (i : Fin n) : d i ≠ 0 :=
  prod_ne_zero_iff.1 (hg.prod ▸ one_ne_zero) i (mem_univ i)

theorem inv (hg : IsDg g d) : IsDg g⁻¹ fun i ↦ (d i)⁻¹ :=
  mt_inv_eq (by
    rw [hg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hg.ne i))

theorem mul {g' : SL n} {d' : Fin n → ℝ} (hg : IsDg g d) (hg' : IsDg g' d') :
    IsDg (g * g') fun i ↦ d i * d' i := by
  rw [IsDg, mt_mul, hg, hg', diagonal_mul_diagonal]

theorem comm {g' : SL n} {d' : Fin n → ℝ} (hg : IsDg g d) (hg' : IsDg g' d') :
    g * g' = g' * g := sl_ext (by rw [hg.mul hg', hg'.mul hg]; simp only [mul_comm])

theorem mul_tv (hg : IsDg g d) {i j : Fin n} (h : i ≠ j) {c c' : ℝ}
    (hc : d i * c = c' * d j) : g * tv h c = tv h c' * g := by
  apply sl_ext
  rw [mt_mul, mt_mul, mt_tv, mt_tv, hg, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [diagonal_mul, mul_diagonal, single_apply, single_apply]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab; exact hc
  · simp

theorem conj_apply (hg : IsDg g d) (k : SL n) (i j : Fin n) :
    mt (g⁻¹ * k * g) i j - (1 : MR n) i j = (mt k i j - (1 : MR n) i j) * (d j / d i) := by
  have : mt (g⁻¹ * k * g) - 1 = mt g⁻¹ * (mt k - 1) * mt g := by
    rw [mul_sub, sub_mul, mul_one, mt_inv_mul]; rfl
  have := congrFun (congrFun this i) j
  rw [hg.inv, hg, mul_diagonal, diagonal_mul] at this
  simp only [Matrix.sub_apply] at this
  rw [this]; ring

end IsDg

/-! ### Generation -/

theorem diag2n_factor {i j : Fin n} (hij : i ≠ j) {c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) :
    diag2n hij c hc = tv hij ((c - 1) / e) * tv hij.symm e * tv hij ((c⁻¹ - 1) / e) *
      tv hij.symm (-(c * e)) := by
  apply sl_ext
  simp only [mt_mul, mt_tv]
  rw [show mt (diag2n hij c hc) = _ from diag2n_coe hij c hc]
  ext p q
  simp only [Matrix.mul_add, mul_one, Matrix.add_mul, one_mul, Matrix.single_mul_single_same,
    ne_eq, hij, hij.symm, not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, Matrix.add_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp_all [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]
  all_goals field_simp
  all_goals ring

theorem eq_top_of_tv_mem [Nontrivial (Fin n)] {H : Subgroup (SL n)}
    (h : ∀ i j (hij : i ≠ j) (c : ℝ), tv hij c ∈ H) : H = ⊤ :=
  eq_top_iff.2 fun g _ ↦ diagonal_transvection_induction' (· ∈ H) g
    (fun i j hij c hc ↦ by
      rw [diag2n_factor hij hc one_ne_zero]
      repeat apply mul_mem
      all_goals exact h _ _ _ _) h fun _ _ ↦ mul_mem

theorem exists_third (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra! H
  have : (univ : Finset (Fin n)) ⊆ {i, j} := fun k _ ↦ by
    by_cases h : k = i
    · simp [h]
    · simp [H k h]
  have := (card_le_card this).trans card_le_two
  simp at this; omega

theorem nontrivial_of_three (hn : 3 ≤ n) : Nontrivial (Fin n) :=
  Fin.nontrivial_iff_two_le.2 (by omega)

/-- `SLₙ(ℝ)` is perfect for `n ≥ 3`. -/
theorem commutator_eq_top (hn : 3 ≤ n) : commutator (SL n) = ⊤ := by
  have := nontrivial_of_three hn
  refine eq_top_of_tv_mem fun i j h c ↦ ?_
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  have : tv hki.symm c * tv hkj 1 * (tv hki.symm c)⁻¹ * (tv hkj 1)⁻¹ = tv h c := by
    rw [tv_comm hki.symm hkj h, mul_one]; group
  rw [← this]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every homomorphism `SLₙ(ℝ) →* ℝ` is trivial. -/
theorem hom_eq_one (φ : SL n →* ℝ) (g : SL n) : φ g = 1 := by
  rw [← MonoidHom.mem_ker]
  rcases subsingleton_or_nontrivial (Fin n) with hs | hn
  · rw [show g = 1 from sl_ext ?_]
    · exact one_mem _
    have := det_mt g
    rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i⟩⟩
    · ext a; exact isEmptyElim a
    · let _ : Unique (Fin n) := uniqueOfSubsingleton i
      rw [det_unique] at this
      ext a b; rw [Subsingleton.elim a default, Subsingleton.elim b default]; simpa using this
  refine (eq_top_of_tv_mem (H := φ.ker) fun i j h c ↦ ?_).ge trivial
  have hc : (2 : ℝ) ≠ 0 := two_ne_zero
  have hd : IsDg (diag2n h 2 hc) _ := diag2n_coe h 2 hc
  have e := congrArg φ (hd.mul_tv h (c := c) (c' := 4 * c) (by simp [h.symm]; ring))
  have h4 : tv h (4 * c) = tv h c ^ 4 := by simpa using tv_nsmul h c 4
  rw [map_mul, map_mul, mul_comm (φ _), h4, map_pow] at e
  have e' := mul_right_cancel₀ (fun z ↦ by
    have := congrArg φ (mul_inv_cancel (diag2n h 2 hc)); rw [map_mul, z] at this; simp at this) e
  have hp : 0 < φ (tv h c) := by
    have h2 : tv h c = tv h (c / 2) * tv h (c / 2) := by rw [← tv_add]; congr 1; ring
    rw [h2, map_mul]
    exact mul_self_pos.2 ((Group.isUnit _).map φ).ne_zero
  rw [MonoidHom.mem_ker]
  exact (pow_left_inj₀ hp.le zero_le_one three_ne_zero).1 (by
    rw [one_pow]; exact mul_right_cancel₀ hp.ne' (by rw [← pow_succ, one_mul]; exact e'.symm))

/-! ### Size -/

/-- Size of `g - 1`. -/
def sz (g : SL n) : ℝ := ∑ i, ∑ j, |mt g i j - (1 : MR n) i j|

theorem ent_le_sz (g : SL n) (i j : Fin n) : |mt g i j - (1 : MR n) i j| ≤ sz g :=
  (single_le_sum (f := fun j ↦ |mt g i j - (1 : MR n) i j|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
  (single_le_sum (f := fun i ↦ ∑ j, |mt g i j - (1 : MR n) i j|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i))

theorem sz_le {g : SL n} {r : ℝ} (h : ∀ i j, |mt g i j - (1 : MR n) i j| ≤ r) :
    sz g ≤ n * n * r := by
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j).trans ?_
  simp [mul_assoc]

theorem cont_sz : Continuous (sz (n := n)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((cont_ent i j).sub continuous_const).abs

theorem abs_one_le (i j : Fin n) : |(1 : MR n) i j| ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem ent_le {g : SL n} {r : ℝ} (h : sz g ≤ r) (i j : Fin n) : |mt g i j| ≤ r + 1 := by
  linarith [abs_sub_abs_le_abs_sub (mt g i j) ((1 : MR n) i j), (ent_le_sz g i j).trans h,
    abs_one_le i j]

theorem sz_le_of {g : SL n} {r : ℝ} (h : ∀ i j, |mt g i j| ≤ r) : sz g ≤ n * n * (r + 1) :=
  sz_le fun i j ↦ (abs_sub _ _).trans (add_le_add (h i j) (abs_one_le i j))

theorem isCompact_sz (r : ℝ) : IsCompact {g : SL n | sz g ≤ r} := by
  have hc : IsCompact (Set.matrix (m := Fin n) (n := Fin n) (Metric.closedBall (0 : ℝ) (r + 1))) :=
    (isCompact_closedBall _ _).matrix
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc).of_isClosed_subset
    (isClosed_le cont_sz continuous_const) fun g hg i j ↦ ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact ent_le hg i j

theorem sz_tv {i j : Fin n} (h : i ≠ j) (c : ℝ) : sz (tv h c) = |c| := by
  simp only [sz, mt_tv, Matrix.add_apply, add_sub_cancel_left, single_apply]
  rw [Fintype.sum_eq_single i fun a ha ↦ by simp [Ne.symm ha],
    Fintype.sum_eq_single j fun b hb ↦ by simp [Ne.symm hb]]
  simp

instance : SecondCountableTopology (SL n) := by
  have : SecondCountableTopology (MR n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n)
    (R := ℝ)).isInducing.secondCountableTopology

instance : T2Space (SL n) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℝ)).isEmbedding.t2Space

instance : MeasurableSpace (SL n) := borel _
instance : BorelSpace (SL n) := ⟨rfl⟩

instance : Amb (SL n) :=
  {
    nrm := sz
    nrm_one := by simp [sz]
    cont_nrm := cont_sz
    compact := isCompact_sz
    perf := hom_eq_one }

/-! ### The Mautner phenomenon -/

variable {ν : GroupSeminorm (SL n)}

theorem nu_sandwich {u v : SL n} (a : ν u = 0) (b : ν v = 0) (g : SL n) : ν (u * g * v) = ν g := by
  have k : ∀ {u v : SL n}, ν u = 0 → ν v = 0 → ∀ g, ν (u * g * v) ≤ ν g := fun {u v} a b g ↦ by
    linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

variable (cont : Tendsto ν (𝓝 1) (𝓝 0))
include cont

theorem nu_diag {i j : Fin n} (h : i ≠ j) (z : ∀ t, ν (tv h t) = 0) {c : ℝ} (hc : c ≠ 0) :
    ν (diag2n h c hc) = 0 := by
  have t := cont.comp (tendsto_tv h.symm)
  have s : Tendsto (fun e : ℝ ↦ -(c * e)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t2 : Tendsto (fun e : ℝ ↦ ν (tv h.symm e) + ν (tv h.symm (-(c * e)))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (t.add (t.comp s)).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto t2 ?_) (apply_nonneg ..)
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  rw [diag2n_factor h hc he]
  refine (map_mul_le_add ..).trans_eq ?_
  rw [nu_sandwich (z _) (z _)]

theorem nu_root {i j : Fin n} (h : i ≠ j) {d : Fin n → ℝ} {g : SL n} (e : mt g = Matrix.diagonal d)
    (z : ν g = 0) (hne : |d i| ≠ |d j|) (t : ℝ) : ν (tv h t) = 0 := by
  have k : ∀ t, ν (tv h (d i * t)) = ν (tv h (d j * t)) := fun t ↦ by
    rw [← nu_sandwich z (v := g⁻¹) (by simpa) (tv h (d j * t))]
    refine congrArg ν (eq_mul_inv_of_mul_eq (sl_ext ?_))
    ext a b
    rw [mt_mul, mt_mul, e, Matrix.mul_diagonal, Matrix.diagonal_mul, tv_apply, tv_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hi : i = a
      · subst hi; simp [h.symm]
      · simp [hi]
    · simp only [hab, if_false]; split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2; ring
      · simp
  generalize d i = a, d j = b at hne k
  wlog lt : |a| < |b| generalizing a b
  · exact this b a hne.symm (fun t ↦ (k t).symm) ((not_lt.1 lt).lt_of_ne hne.symm)
  have p := (abs_nonneg a).trans_lt lt
  have hb := abs_pos.1 p
  have s : Tendsto (fun n : ℕ ↦ (a / b) ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := a / b)
      (by rwa [abs_div, div_lt_one p])).mul_const t
  refine tendsto_const_nhds_iff.1 ((cont.comp ((tendsto_tv h).comp s)).congr fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    have := k ((a / b) ^ n * t / b)
    rw [mul_div_cancel₀ _ hb] at this
    refine .trans ?_ (this.trans ih)
    exact congrArg (fun t ↦ ν (tv h t)) (by ring)

/-- **Mautner phenomenon.** A continuous seminorm on `SLₙ(ℝ)` vanishing on one root group
vanishes. -/
theorem nu_eq_zero {i j : Fin n} (h : i ≠ j) (z : ∀ t, ν (tv h t) = 0) (g : SL n) : ν g = 0 := by
  have : Nontrivial (Fin n) := ⟨i, j, h⟩
  have hc : (3 : ℝ) ≠ 0 := by norm_num
  let d : Fin n → ℝ := fun k ↦ if k = i then 3 else if k = j then (3 : ℝ)⁻¹ else 1
  have hd : mt (diag2n h 3 hc) = diagonal d := diag2n_coe h 3 hc
  have z0 := nu_diag cont h z hc
  have di : d i = 3 := if_pos rfl
  have dj : d j = 3⁻¹ := by simp [d, h.symm]
  have dk : ∀ k, k ≠ i → k ≠ j → d k = 1 := fun k a b ↦ by simp [d, a, b]
  have r1 : ∀ k (hk : i ≠ k) t, ν (tv hk t) = 0 := fun k hk ↦
    nu_root cont hk hd z0 (by
      rw [di]; by_cases e : k = j
      · rw [e, dj]; norm_num
      · rw [dk k hk.symm e]; norm_num)
  have r2 : ∀ k (hk : j ≠ k) t, ν (tv hk t) = 0 := fun k hk ↦
    nu_root cont hk hd z0 (by
      rw [dj]; by_cases e : k = i
      · rw [e, di]; norm_num
      · rw [dk k e hk.symm]; norm_num)
  have r : ∀ a b (hab : a ≠ b) t, ν (tv hab t) = 0 := fun a b hab ↦ by
    by_cases ha : i = a
    · subst ha; exact r1 b hab
    by_cases hb : j = a
    · subst hb; exact r2 b hab
    refine nu_root cont hab (diag2n_coe ha 3 hc) (nu_diag cont ha (r1 a ha) hc) ?_
    by_cases e : b = i <;> simp [e, hab.symm, ha, Ne.symm ha] <;> norm_num
  exact diagonal_transvection_induction' (ν · = 0) g (fun i j h _ ↦ nu_diag cont h (r i j h)) r
    fun u v a b ↦ by simpa using nu_sandwich a b 1

end

end LayerPart.Sh
