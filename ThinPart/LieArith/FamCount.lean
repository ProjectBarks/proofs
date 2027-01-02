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

public import ThinPart.LieArith.MatCount
public import ThinPart.LieArith.LatCount
public import ThinPart.OrbitGeom.Span

@[expose] public section

set_option linter.all false

/-!
# Counting conjugacy classes of families spanning a matrix algebra

Families `b : n × n → Matrix n n K` with nonzero discriminant `OrbitGeom.disc b`, in the format
of `ThinPart.OrbitGeom.Span`.

* `small_of_emb`: bounds at the complex embeddings give a bound in the sense of `Small`.
* `card_classes_le`: the number of `GL`-conjugacy classes of such families whose traces of
  double and triple products are integral of size `≤ H` is at most `exp (C (H + [K:ℚ]))`.
* `card_in_class_le`: inside one class, the number of orbits is controlled by the norm of the
  discriminant.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField NumberField.InfinitePlace Module Finset Real Matrix

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-! ### From embeddings to places -/

theorem sum_emb (f : InfinitePlace K → ℝ) : ∑ σ : K →+* ℂ, f (InfinitePlace.mk σ) = tot f := by
  classical
  rw [tot, ← sum_fiberwise univ InfinitePlace.mk]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, card_filter_mk_eq,
    nsmul_eq_mul]

open scoped Classical in
/-- The profile obtained by adding the values at the embeddings above each place. -/
def ofEmb (f : (K →+* ℂ) → ℝ) (w : InfinitePlace K) : ℝ := ∑ σ with InfinitePlace.mk σ = w, f σ

theorem le_ofEmb {f : (K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (σ : K →+* ℂ) :
    f σ ≤ ofEmb f (InfinitePlace.mk σ) := by
  classical
  exact single_le_sum (fun τ _ => hf τ) (by simp)

theorem ofEmb_nonneg {f : (K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (w : InfinitePlace K) :
    0 ≤ ofEmb f w := sum_nonneg fun σ _ => hf σ

theorem tot_ofEmb_le {f : (K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    tot (ofEmb f) ≤ 2 * ∑ σ, f σ := by
  classical
  rw [← sum_fiberwise univ InfinitePlace.mk, mul_sum]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (ofEmb_nonneg hf w)
  have : mult w ≤ 2 := by unfold mult; split_ifs <;> norm_num
  exact_mod_cast this

theorem bdd_ofEmb {f : (K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) {x : 𝓞 K}
    (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (f σ)) : Bdd (ofEmb f) x := fun w => by
  have := (hx w.embedding).trans (exp_le_exp.2 (le_ofEmb hf w.embedding))
  rwa [mk_embedding, norm_embedding_eq] at this

/-- Bounds at the complex embeddings. -/
theorem small_of_emb {ι : Type*} {x : ι → 𝓞 K} (f : (K →+* ℂ) → ℝ) (hf : ∀ σ, 0 ≤ f σ)
    (hx : ∀ i (σ : K →+* ℂ), ‖σ (x i)‖ ≤ exp (f σ)) : Small (2 * ∑ σ, f σ) x :=
  ⟨ofEmb f, ofEmb_nonneg hf, tot_ofEmb_le hf, fun i => bdd_ofEmb hf (hx i)⟩

/-- An integral element of `K` as an element of `𝓞 K` (junk value `0` otherwise). -/
def toInt (x : K) : 𝓞 K :=
  open scoped Classical in if h : IsIntegral ℤ x then ⟨x, h⟩ else 0

theorem coe_toInt {x : K} (h : IsIntegral ℤ x) : ((toInt x : 𝓞 K) : K) = x := by
  have : toInt x = ⟨x, h⟩ := by unfold toInt; exact dif_pos h
  rw [this]; rfl

theorem alg_toInt {x : K} (h : IsIntegral ℤ x) : algebraMap (𝓞 K) K (toInt x) = x :=
  coe_toInt h

/-! ### Classes under `GL` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation of a matrix. -/
def cj (g : (Matrix n n K)ˣ) (M : Matrix n n K) : Matrix n n K :=
  (g : Matrix n n K) * M * (g⁻¹ : (Matrix n n K)ˣ)

theorem cj_mul (g : (Matrix n n K)ˣ) (M N : Matrix n n K) : cj g (M * N) = cj g M * cj g N := by
  simp only [cj, mul_assoc, Units.inv_mul_cancel_left]

theorem trace_cj (g : (Matrix n n K)ˣ) (M : Matrix n n K) : (cj g M).trace = M.trace :=
  trace_units_conj g M

theorem cj_cj (g h : (Matrix n n K)ˣ) (M : Matrix n n K) : cj g (cj h M) = cj (g * h) M := by
  simp only [cj, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem cj_one (M : Matrix n n K) : cj 1 M = M := by simp [cj]

theorem cj_inv_cj (g : (Matrix n n K)ˣ) (M : Matrix n n K) : cj g⁻¹ (cj g M) = M := by
  rw [cj_cj, inv_mul_cancel, cj_one]

theorem cj_cj_inv (g : (Matrix n n K)ˣ) (M : Matrix n n K) : cj g (cj g⁻¹ M) = M := by
  rw [cj_cj, mul_inv_cancel, cj_one]

/-- Conjugation as a linear map. -/
def cjL (g : (Matrix n n K)ˣ) : Matrix n n K →ₗ[K] Matrix n n K :=
  LinearMap.mulLeft K (g : Matrix n n K) ∘ₗ LinearMap.mulRight K ((g⁻¹ : (Matrix n n K)ˣ) : _)

theorem cjL_apply (g : (Matrix n n K)ˣ) (M : Matrix n n K) : cjL g M = cj g M := by
  simp [cjL, cj, mul_assoc]

/-- The trace invariants of a family. -/
def inv (b : n × n → Matrix n n K) : (n × n) × (n × n) × Option (n × n) → K
  | (i, j, none) => (b i * b j).trace
  | (i, j, some k) => (b i * b j * b k).trace

/-- The family has nonzero discriminant and integral trace invariants. -/
def Good (b : n × n → Matrix n n K) : Prop := OrbitGeom.disc b ≠ 0 ∧ ∀ p, IsIntegral ℤ (inv b p)

/-- The integral code of a family. -/
def code (b : n × n → Matrix n n K) : (n × n) × (n × n) × Option (n × n) → 𝓞 K :=
  fun p => toInt (inv b p)

/-- The integral Gram matrix. -/
def igram (b : n × n → Matrix n n K) : Matrix (n × n) (n × n) (𝓞 K) :=
  Matrix.of fun i j => code b (i, j, none)

theorem gram_eq (b : n × n → Matrix n n K) : gram mtrForm b = OrbitGeom.gram b := rfl

theorem map_igram {b : n × n → Matrix n n K} (hb : Good b) :
    (igram b).map (algebraMap (𝓞 K) K) = gram mtrForm b :=
  Matrix.ext fun i j => alg_toInt (hb.2 (i, j, none))

/-- The basis given by a family. -/
def fbasis {b : n × n → Matrix n n K} (hb : OrbitGeom.disc b ≠ 0) :
    Basis (n × n) K (Matrix n n K) :=
  basisOfGram (β := mtrForm) hb (by simp [finrank_matrix])

theorem coe_fbasis {b : n × n → Matrix n n K} (hb : OrbitGeom.disc b ≠ 0) : ⇑(fbasis hb) = b :=
  coe_basisOfGram _ _

/-- Families with the same code are conjugate. -/
theorem exists_cj_of_code_eq {b b' : n × n → Matrix n n K} (hb : Good b) (hb' : Good b')
    (h : code b = code b') : ∃ g, ∀ i, cj g (b i) = b' i := by
  have e : ∀ p, inv b p = inv b' p := fun p => by
    rw [← coe_toInt (hb.2 p), ← coe_toInt (hb'.2 p)]
    exact congrArg _ (congrFun h p)
  obtain ⟨g, hg, -⟩ := exists_conj_of_trace_eq (b := fbasis hb.1) (b' := fbasis hb'.1)
    (fun i j => by rw [coe_fbasis, coe_fbasis]; exact e (i, j, none))
    (fun i j k => by rw [coe_fbasis, coe_fbasis]; exact e (i, j, some k))
  exact ⟨g, fun i => by have := hg i; rwa [coe_fbasis, coe_fbasis] at this⟩

variable (n) in
/-- The number of trace invariants. -/
abbrev nInv : ℕ := Fintype.card ((n × n) × (n × n) × Option (n × n))

/-- **Counting `GL`-classes of families**, with at most `m` objects per class. -/
theorem card_classes_le {α : Type*} (F : Finset α) (b : α → n × n → Matrix n n K) {H m : ℝ}
    (hb : ∀ a ∈ F, Good (b a)) (hH : ∀ a ∈ F, Small H (code (b a)))
    (hm : ∀ G : Finset α, G ⊆ F →
      (∀ x ∈ G, ∀ y ∈ G, ∃ g, ∀ i, cj g (b x i) = b y i) → (G.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * exp (cntExp (nInv n) (finrank ℚ K) H) :=
  card_of_code_le F (fun a => code (b a)) hH fun G hG hc =>
    hm G hG fun x hx y hy => exists_cj_of_code_eq (hb x (hG hx)) (hb y (hG hy)) (hc x hx y hy)

/-! ### Inside one class -/

/-- The norm of the discriminant of a family. -/
def ndisc (b : n × n → Matrix n n K) : ℝ := nm (igram b).det

theorem coe_det_igram {b : n × n → Matrix n n K} (hb : Good b) :
    ((igram b).det : K) = OrbitGeom.disc b := by
  change algebraMap (𝓞 K) K _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_igram hb]; rfl

theorem det_igram_ne_zero {b : n × n → Matrix n n K} (hb : Good b) : (igram b).det ≠ 0 :=
  fun h => hb.1 (by rw [← coe_det_igram hb, h]; simp)

/-- The number of possible lattices for a family. -/
def latBound (b : n × n → Matrix n n K) : ℝ :=
  ndisc b ^ (Fintype.card (n × n) * Fintype.card (n × n))

/-- An `𝓞 K`-module of matrices on which the trace form is integral. -/
def IntLat (Λ : Submodule (𝓞 K) (Matrix n n K)) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (x * y).trace

/-- The conjugate of a lattice. -/
def cjLat (g : (Matrix n n K)ˣ) (Λ : Submodule (𝓞 K) (Matrix n n K)) :
    Submodule (𝓞 K) (Matrix n n K) := Λ.map ((cjL g).restrictScalars (𝓞 K))

theorem mem_cjLat {g : (Matrix n n K)ˣ} {Λ : Submodule (𝓞 K) (Matrix n n K)}
    {x : Matrix n n K} : x ∈ cjLat g Λ ↔ cj g⁻¹ x ∈ Λ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change cj g⁻¹ (cjL g y) ∈ Λ
    rwa [cjL_apply, cj_inv_cj]
  · exact fun h => ⟨_, h, (cjL_apply g _).trans (cj_cj_inv g x)⟩

/-- **Counting inside one class.** Let `Λ` be a lattice with integral trace form containing all
members of the families `b x`, all conjugate to `b₀`. If at most `m` of the objects have
conjugators `g x` from `b₀` with the same lattice `g⁻¹ Λ g` (equivalently, if the conjugators
between them normalize `Λ`), then `#F ≤ m N(disc b₀)^(|n|^4)`. -/
theorem card_in_class_le {α : Type*} (F : Finset α) (b : α → n × n → Matrix n n K)
    {b₀ : n × n → Matrix n n K} (hb₀ : Good b₀) (g : α → (Matrix n n K)ˣ)
    (hg : ∀ x ∈ F, ∀ i, cj (g x) (b₀ i) = b x i)
    {Λ : Submodule (𝓞 K) (Matrix n n K)} (hΛ : IntLat Λ) (hmem : ∀ x ∈ F, ∀ i, b x i ∈ Λ)
    {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ G : Finset α, G ⊆ F →
      (∀ x ∈ G, ∀ y ∈ G, ∀ M, cj (g y * (g x)⁻¹) M ∈ Λ ↔ M ∈ Λ) → (G.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * latBound b₀ := by
  classical
  let L : α → Submodule (𝓞 K) (Matrix n n K) := fun x => cjLat (g x)⁻¹ Λ
  have hL : ∀ x M, M ∈ L x ↔ cj (g x) M ∈ Λ := fun x M => by simp only [L, mem_cjLat, inv_inv]
  have hcard : ((F.image L).card : ℝ) ≤ latBound b₀ := by
    have := card_lattices_le' (fbasis hb₀.1) (igram b₀)
      (by rw [coe_fbasis]; exact map_igram hb₀) (by rw [coe_fbasis]; exact hb₀.1) (F.image L)
      (fun M hM i => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hM
        rw [hL, coe_fbasis, hg x hx]; exact hmem x hx i)
      (fun M hM y hy k => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hM
        rw [coe_fbasis]
        change IsIntegral ℤ (y * b₀ k).trace
        rw [← trace_cj (g x), cj_mul, hg x hx]
        exact hΛ _ ((hL x y).1 hy) _ (hmem x hx k))
    unfold latBound ndisc nm
    exact_mod_cast this
  calc (F.card : ℝ) = ∑ M ∈ F.image L, ((F.filter fun x => L x = M).card : ℝ) := by
        rw [card_eq_sum_card_image L F]; push_cast; rfl
    _ ≤ ∑ _M ∈ F.image L, m := sum_le_sum fun M _ =>
        hm _ (filter_subset _ _) fun x hx y hy N => by
          have e : L x = L y := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
          have := hL y (cj (g x)⁻¹ N)
          rw [← e, hL, cj_cj_inv] at this
          rw [← cj_cj]; exact this.symm
    _ = m * (F.image L).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard hm0

/-- The discriminant of a family of size `H` has norm at most `exp (|n|² (H + |n|² d))`. -/
theorem ndisc_le {b : n × n → Matrix n n K} {H : ℝ} (hb : Good b) (hH : Small H (code b)) :
    ndisc b ≤ exp (Fintype.card (n × n) * (H + Fintype.card (n × n) * finrank ℚ K)) := by
  obtain ⟨r, hr, hH, h⟩ := hH
  refine (MBdd.det (A := igram b) fun i j => h (i, j, none)).nm_le.trans (exp_le_exp.2 ?_)
  rw [tot_mul, tot_add, tot_const]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)


/-- **Counting orbits of families.** -/
theorem card_orbits_le {α : Type*} (F : Finset α) (b : α → n × n → Matrix n n K) {H m : ℝ}
    (hb : ∀ a ∈ F, Good (b a)) (hH : ∀ a ∈ F, Small H (code (b a)))
    {Λ : Submodule (𝓞 K) (Matrix n n K)} (hΛ : IntLat Λ) (hmem : ∀ x ∈ F, ∀ i, b x i ∈ Λ)
    (hm0 : 0 ≤ m)
    (hm : ∀ G : Finset α, G ⊆ F →
      (∀ x ∈ G, ∀ y ∈ G, ∃ g, (∀ i, cj g (b x i) = b y i) ∧ ∀ M, cj g M ∈ Λ ↔ M ∈ Λ) →
        (G.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * exp ((Fintype.card (n × n) * Fintype.card (n × n) : ℕ) *
      (Fintype.card (n × n) * (H + Fintype.card (n × n) * finrank ℚ K))) *
        exp (cntExp (nInv n) (finrank ℚ K) H) := by
  classical
  refine card_classes_le F b hb hH fun G hG hc => ?_
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  choose! g hg using hc x₀ hx₀
  refine (card_in_class_le G b (hb x₀ (hG hx₀)) g hg hΛ (fun x hx => hmem x (hG hx)) hm0
    fun G' hG' hn => hm G' (hG'.trans hG) fun x hx y hy => ⟨_, fun i => ?_, hn x hx y hy⟩).trans
    (mul_le_mul_of_nonneg_left ?_ hm0)
  · rw [← hg x (hG' hx), ← hg y (hG' hy), ← cj_cj, cj_inv_cj]
  · rw [exp_nat_mul]
    exact pow_le_pow_left₀ (nm_nonneg _) (ndisc_le (hb x₀ (hG hx₀)) (hH x₀ (hG hx₀))) _


/-! ### The lattice spanned by a group -/

/-- The `𝓞 K`-span of the image of a representation. -/
def repLat {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K) : Submodule (𝓞 K) (Matrix n n K) :=
  Submodule.span (𝓞 K) (Set.range ρ)

theorem mem_repLat {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K) (γ : Γ) : ρ γ ∈ repLat ρ :=
  Submodule.subset_span ⟨γ, rfl⟩

theorem intLat_repLat {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K)
    (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace) : IntLat (repLat ρ) := by
  have key : ∀ (f : Matrix n n K →ₗ[K] K), (∀ γ, IsIntegral ℤ (f (ρ γ))) →
      ∀ x ∈ repLat ρ, IsIntegral ℤ (f x) := fun f hf x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact hf γ
    | zero => rw [map_zero]; exact isIntegral_zero
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul r x _ hx =>
      rw [← algebraMap_smul K r, map_smul, smul_eq_mul]
      exact (RingOfIntegers.isIntegral_coe r).mul hx
  intro x hx y hy
  refine key (mtrForm.flip y) (fun γ => ?_) x hx
  exact key (mtrForm (ρ γ)) (fun δ => by
    change IsIntegral ℤ (ρ γ * ρ δ).trace; rw [← map_mul]; exact hρ _) y hy

theorem good_of_rep {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K)
    (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace) {g : n × n → Γ}
    (hg : OrbitGeom.disc (fun i => ρ (g i)) ≠ 0) : Good fun i => ρ (g i) := by
  refine ⟨hg, ?_⟩
  rintro ⟨i, j, _ | k⟩ <;> simp only [inv, ← map_mul] <;> exact hρ _

/-- Size of the code from bounds on the traces of double and triple products. -/
theorem small_code {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K)
    (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace) (g : n × n → Γ) (f : (K →+* ℂ) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) (h2 : ∀ i j σ, ‖σ (ρ (g i * g j)).trace‖ ≤ exp (f σ))
    (h3 : ∀ i j k σ, ‖σ (ρ (g i * g j * g k)).trace‖ ≤ exp (f σ)) :
    Small (2 * ∑ σ, f σ) (code fun i => ρ (g i)) := by
  refine small_of_emb f hf ?_
  rintro ⟨i, j, _ | k⟩ σ <;> simp only [code, inv, ← map_mul, coe_toInt (hρ _)]
  exacts [h2 i j σ, h3 i j k σ]

end

end LieArith
