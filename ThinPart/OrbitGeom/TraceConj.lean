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

public import ThinPart.OrbitGeom.Span

@[expose] public section

set_option linter.all false

/-!
# Traces determine a spanning family up to conjugacy

Two families of matrices spanning `Matrix n n E` with the same traces of products of two and
three members are simultaneously conjugate. Further matrices are then determined by the traces
of their products with the members. This reduces counting conjugacy classes of irreducible
tuples to counting tuples of traces.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace OrbitGeom

open Finset Matrix

variable {E n : Type*} [Field E] [Fintype n] [DecidableEq n]

/-- Induction principle for linear statements about matrices. -/
theorem matrix_ind {P : Matrix n n E → Prop} (h0 : P 0) (hadd : ∀ X Y, P X → P Y → P (X + Y))
    (hsmul : ∀ (c : E) X, P X → P (c • X)) (hs : ∀ i j, P (single i j 1)) (X : Matrix n n E) :
    P X := by
  rw [matrix_eq_sum_single X]
  refine sum_induction _ P hadd h0 fun i _ => sum_induction _ P hadd h0 fun j _ => ?_
  have := hsmul (X i j) _ (hs i j)
  rwa [smul_single, smul_eq_mul, mul_one] at this

/-- **Skolem–Noether for matrix algebras.** An injective multiplicative linear endomorphism of
`Matrix n n E` is conjugation by an invertible matrix. -/
theorem exists_conj_of_mul [Nonempty n] (f : Matrix n n E →ₗ[E] Matrix n n E)
    (hf : Function.Injective f) (hmul : ∀ X Y, f (X * Y) = f X * f Y) :
    ∃ P : Matrix n n E, IsUnit P ∧ ∀ X, f X * P = P * X := by
  obtain ⟨k⟩ := ‹Nonempty n›
  let e : n → n → Matrix n n E := fun i j => f (single i j 1)
  have hee : ∀ i j l x, e i j *ᵥ (e j l *ᵥ x) = e i l *ᵥ x := fun i j l x => by
    simp only [e, mulVec_mulVec, ← hmul, single_mul_single_same, mul_one]
  have hne : ∀ i j l m x, j ≠ l → e i j *ᵥ (e l m *ᵥ x) = 0 := fun i j l m x h => by
    simp only [e, mulVec_mulVec, ← hmul, single_mul_single_of_ne _ _ _ _ h, map_zero,
      zero_mulVec]
  have hek : e k k ≠ 0 := fun h => by
    have := congrFun (congrFun ((map_eq_zero_iff f hf).1 h) k) k
    simp at this
  obtain ⟨v, hv⟩ : ∃ v, e k k *ᵥ v ≠ 0 := by
    by_contra! h
    exact hek (toLin'.injective (LinearMap.ext fun v => by simpa using h v))
  let P : Matrix n n E := Matrix.of fun r i => (e i k *ᵥ v) r
  have hP : ∀ x, P *ᵥ x = ∑ i, x i • (e i k *ᵥ v) := fun x => by
    ext r; simp [P, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hcol : ∀ i j, e i j *ᵥ (e j k *ᵥ v) = e i k *ᵥ v := fun i j => hee i j k v
  have hPe : ∀ i j x, e i j *ᵥ (P *ᵥ x) = x j • (e i k *ᵥ v) := fun i j x => by
    rw [hP, mulVec_sum, sum_eq_single j]
    · rw [mulVec_smul, hcol]
    · intro l _ hl; rw [mulVec_smul, hne i j l k v hl.symm, smul_zero]
    · simp
  have hnz : ∀ i, e i k *ᵥ v ≠ 0 := fun i h => hv (by rw [← hcol k i, h, mulVec_zero])
  refine ⟨P, ?_, fun X => ?_⟩
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx, hPx⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have := hPe k j x
    rw [hPx, mulVec_zero] at this
    exact smul_ne_zero hj (hnz k) this.symm
  · refine matrix_ind (P := fun X => f X * P = P * X) (by simp)
      (fun X Y hX hY => by simp only [map_add, add_mul, mul_add, hX, hY])
      (fun c X hX => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, hX])
      (fun i j => ?_) X
    refine toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [toLin'_apply, ← mulVec_mulVec]
    change e i j *ᵥ (P *ᵥ x) = _
    rw [hPe, hP]
    simp [single_mulVec, Function.update_apply, ite_smul]

variable {b b' : n × n → Matrix n n E}

/-- The linear map sending `b i` to `b' i`. -/
noncomputable def transport (b b' : n × n → Matrix n n E) : Matrix n n E →ₗ[E] Matrix n n E where
  toFun T := (disc b)⁻¹ • ∑ i, coef b T i • b' i
  map_add' X Y := by
    simp only [coef, mul_add, trace_add, mulVec, dotProduct, sum_add_distrib, add_smul, smul_add]
  map_smul' c X := by
    simp only [coef, mul_smul_comm, trace_smul, smul_eq_mul, mulVec, dotProduct, mul_left_comm _ c,
      ← mul_sum, mul_smul, ← smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

theorem eq_comb (hb : disc b ≠ 0) (T : Matrix n n E) :
    T = (disc b)⁻¹ • ∑ i, coef b T i • b i := by
  rw [← disc_smul_eq hb, inv_smul_smul₀ hb]

theorem coef_self (hb : disc b ≠ 0) (i : n × n) : coef b (b i) = disc b • Pi.single i 1 := by
  have : b i = ∑ j, (Pi.single i 1 : n × n → E) j • b j := by simp [Pi.single_apply]
  conv_lhs => rw [this]
  rw [coef, trace_comb, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl

theorem transport_self (hb : disc b ≠ 0) (i : n × n) : transport b b' (b i) = b' i := by
  change (disc b)⁻¹ • ∑ j, coef b (b i) j • b' j = _
  rw [coef_self hb]
  simp [Pi.single_apply, inv_smul_smul₀ hb]

theorem comb_ind (hb : disc b ≠ 0) {P : Matrix n n E → Prop} (h0 : P 0)
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (hsmul : ∀ (c : E) X, P X → P (c • X))
    (hs : ∀ i, P (b i)) (X : Matrix n n E) : P X := by
  obtain ⟨c, rfl⟩ := comb_surj hb X
  exact sum_induction _ P hadd h0 fun i _ => hsmul _ _ (hs i)

theorem ext_of_trace (hb : disc b ≠ 0) {X Y : Matrix n n E}
    (h : ∀ j, (b j * X).trace = (b j * Y).trace) : X = Y := by
  rw [eq_comb hb X, eq_comb hb Y]
  simp only [coef, h]

/-- **Traces determine the conjugacy class.** -/
theorem exists_conj_of_trace [Nonempty n] (hb : disc b ≠ 0)
    (h2 : ∀ i j, (b i * b j).trace = (b' i * b' j).trace)
    (h3 : ∀ i j k, (b i * (b j * b k)).trace = (b' i * (b' j * b' k)).trace) :
    ∃ P : (Matrix n n E)ˣ, ∀ i, b' i = P * b i * (↑P⁻¹ : Matrix n n E) := by
  have hG : gram b' = gram b := by ext i j; exact (h2 i j).symm
  have hD : disc b' = disc b := by rw [disc, disc, hG]
  have hb' : disc b' ≠ 0 := hD ▸ hb
  set f := transport b b'
  have hf : ∀ i, f (b i) = b' i := transport_self hb
  have htr : ∀ i X, (b' i * f X).trace = (b i * X).trace := fun i =>
    comb_ind hb (by simp) (fun X Y hX hY => by simp only [map_add, mul_add, trace_add, hX, hY])
      (fun c X hX => by simp only [map_smul, mul_smul_comm, trace_smul, hX])
      (fun j => by rw [hf, h2])
  have hinj : Function.Injective f := fun X Y h =>
    ext_of_trace hb fun j => by rw [← htr, ← htr, h]
  have hmul1 : ∀ j k, f (b j * b k) = b' j * b' k := fun j k =>
    ext_of_trace hb' fun i => by rw [htr, h3]
  have hmul2 : ∀ j Y, f (b j * Y) = b' j * f Y := fun j =>
    comb_ind hb (by simp) (fun X Y hX hY => by simp only [map_add, mul_add, hX, hY])
      (fun c X hX => by simp only [map_smul, mul_smul_comm, hX])
      (fun k => by rw [hf, hmul1])
  have hmul : ∀ X Y, f (X * Y) = f X * f Y := fun X Y =>
    comb_ind hb (P := fun X => f (X * Y) = f X * f Y) (by simp)
      (fun X Z hX hZ => by simp only [map_add, add_mul, hX, hZ])
      (fun c X hX => by simp only [map_smul, smul_mul_assoc, hX])
      (fun j => by rw [hf, hmul2]) X
  obtain ⟨P, ⟨U, rfl⟩, hU⟩ := exists_conj_of_mul f hinj hmul
  refine ⟨U, fun i => ?_⟩
  rw [← hU, hf, Units.mul_inv_cancel_right]

/-- Once the family is fixed, any further matrix is determined by traces. -/
theorem eq_conj_of_trace (hb : disc b ≠ 0) (P : (Matrix n n E)ˣ)
    (hP : ∀ i, b' i = P * b i * (↑P⁻¹ : Matrix n n E)) {X Y : Matrix n n E}
    (h : ∀ j, (b j * X).trace = (b' j * Y).trace) : Y = P * X * (↑P⁻¹ : Matrix n n E) := by
  have : (↑P⁻¹ : Matrix n n E) * Y * P = X := by
    refine ext_of_trace hb fun j => ?_
    rw [h, hP, ← mul_assoc, ← mul_assoc, trace_mul_comm _ (P : Matrix n n E)]
    simp only [mul_assoc]
  rw [mul_assoc (P : Matrix n n E), ← this]
  simp [mul_assoc]

/-! ### Tuples -/

/-- Evaluation of a word in a tuple of matrices. -/
def evalW {ι : Type*} (a : ι → Matrix n n E) (w : List ι) : Matrix n n E := (w.map a).prod

@[simp] theorem evalW_append {ι : Type*} (a : ι → Matrix n n E) (w w' : List ι) :
    evalW a (w ++ w') = evalW a w * evalW a w' := by simp [evalW]

/-- Words of length at most `k` in the tuple `a`. -/
def words {ι : Type*} (a : ι → Matrix n n E) (k : ℕ) : Set (Matrix n n E) :=
  {X | ∃ w : List ι, w.length ≤ k ∧ evalW a w = X}

theorem span_words_mono {ι : Type*} (a : ι → Matrix n n E) :
    Monotone fun k => Submodule.span E (words a k) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨w, hw, e⟩ => ⟨w, hw.trans h, e⟩

theorem mul_mem_span_words {ι : Type*} (a : ι → Matrix n n E) (i : ι) {k : ℕ}
    {X : Matrix n n E} (hX : X ∈ Submodule.span E (words a k)) :
    a i * X ∈ Submodule.span E (words a (k + 1)) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨i :: w, by simpa using hw, by simp [evalW]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- If words in `a` span all matrices, so do words of length at most `|n|²`. -/
theorem span_words_eq_top {ι : Type*} (a : ι → Matrix n n E)
    (h : Submodule.span E (Set.range (evalW a)) = ⊤) :
    Submodule.span E (words a (Fintype.card (n × n))) = ⊤ := by
  set W := fun k => Submodule.span E (words a k)
  have hstab : ∀ k, W (k + 1) ≤ W k → ⊤ ≤ W k := fun k hk => by
    rw [← h, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
    | cons i w ih => exact hk (mul_mem_span_words a i ih)
  have hdim : Module.finrank E (Matrix n n E) = Fintype.card (n × n) := by
    simp [Module.finrank_matrix]
  have key : ∀ k, ⊤ ≤ W k ∨ k + 1 ≤ Module.finrank E (W k) := by
    intro k
    induction k with
    | zero =>
      rcases isEmpty_or_nonempty n with hn | hn
      · exact .inl fun X _ => Subsingleton.elim (0 : Matrix n n E) X ▸ zero_mem _
      · right
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have : (1 : Matrix n n E) ∈ W 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
        rw [Submodule.finrank_eq_zero.1 h0] at this
        exact one_ne_zero this
    | succ k ih =>
      rcases ih with ih | ih
      · exact .inl (ih.trans (span_words_mono a k.le_succ))
      · by_cases hle : W (k + 1) ≤ W k
        · exact .inl ((hstab k hle).trans (span_words_mono a k.le_succ))
        · right
          have := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (span_words_mono a k.le_succ) fun e => hle e.ge)
          exact Nat.succ_le_of_lt (ih.trans_lt this)
  rcases key (Fintype.card (n × n)) with h' | h'
  · exact eq_top_iff.2 h'
  · have := Submodule.finrank_le (W (Fintype.card (n × n)))
    omega

/-- The length of words whose traces determine a tuple up to conjugacy. -/
def wordLen (n : Type*) [Fintype n] : ℕ := 3 * Fintype.card (n × n) + 1

/-- **Rigidity of tuples.** If the words in the tuple `a` span all matrices and `a'` has the
same traces on all words of length at most `wordLen n`, then `a'` is conjugate to `a`. -/
theorem exists_conj_tuple [Nonempty n] {ι : Type*} (a a' : ι → Matrix n n E)
    (h : Submodule.span E (Set.range (evalW a)) = ⊤)
    (htr : ∀ w : List ι, w.length ≤ wordLen n → (evalW a w).trace = (evalW a' w).trace) :
    ∃ P : (Matrix n n E)ˣ, ∀ i, a' i = P * a i * (↑P⁻¹ : Matrix n n E) := by
  obtain ⟨b, hb, hd⟩ := exists_disc_ne_zero (span_words_eq_top a h)
  choose w hw hwb using hb
  obtain rfl : (fun i => evalW a (w i)) = b := funext hwb
  unfold wordLen at htr
  obtain ⟨P, hP⟩ := exists_conj_of_trace (b' := fun i => evalW a' (w i)) hd
    (fun i j => by
      have := hw i; have := hw j
      simpa using htr (w i ++ w j) (by simp only [List.length_append, List.length_singleton]; omega))
    (fun i j k => by
      have := hw i; have := hw j; have := hw k
      simpa using htr (w i ++ (w j ++ w k)) (by simp only [List.length_append, List.length_singleton]; omega))
  refine ⟨P, fun i => eq_conj_of_trace hd P hP fun j => ?_⟩
  have := hw j
  simpa [evalW] using htr (w j ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)


/-- Operator norms of words. -/
theorem evalW_le {ι : Type*} {A : AbsoluteValue E ℝ} (N : Gauge A (n → E))
    {a : ι → Matrix n n E} {M : ℝ} (hM : 1 ≤ M) (ha : ∀ i u, N (a i *ᵥ u) ≤ M * N u)
    (w : List ι) (u : n → E) : N (evalW a w *ᵥ u) ≤ M ^ w.length * N u := by
  induction w with
  | nil => simp [evalW]
  | cons i w ih =>
    rw [show evalW a (i :: w) = a i * evalW a w from rfl, ← mulVec_mulVec, List.length_cons,
      pow_succ', mul_assoc]
    exact (ha i _).trans (mul_le_mul_of_nonneg_left ih (by linarith))

/-- Counting conjugacy classes of tuples by their traces: a set of pairwise non-conjugate
generating tuples injects into the set of trace functions on short words. -/
theorem card_le_of_traces [Nonempty n] {ι κ : Type*} (T : Finset κ) (a : κ → ι → Matrix n n E)
    (hgen : ∀ t ∈ T, Submodule.span E (Set.range (evalW (a t))) = ⊤)
    (hconj : ∀ t ∈ T, ∀ t' ∈ T, ∀ P : (Matrix n n E)ˣ,
      (∀ i, a t' i = P * a t i * (↑P⁻¹ : Matrix n n E)) → t = t')
    (V : Finset ({w : List ι // w.length ≤ wordLen n} → E))
    (hV : ∀ t ∈ T, (fun w : {w : List ι // w.length ≤ wordLen n} => (evalW (a t) w).trace) ∈ V) :
    T.card ≤ V.card := by
  refine card_le_card_of_injOn _ hV fun t ht t' ht' heq => ?_
  obtain ⟨P, hP⟩ := exists_conj_tuple (a t) (a t') (hgen t ht) fun w hw => congrFun heq ⟨w, hw⟩
  exact hconj t ht t' ht' P hP

end OrbitGeom
