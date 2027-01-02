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

public import ThinPart.GapTheory.AdjReduction
public import ThinPart.GapTheory.WordEscape

@[expose] public section

set_option linter.all false

/-!
# Functions of bounded degree and escape at good points

`polyFun F ρ q W` is the space of `W`-valued functions on `G` that are linear in
`wordRep F ρ q`. These are the polynomials of degree at most `q` in the entries of `ρ g` and
`ρ g⁻¹`. At a good point `x`, a function on tuples that is of degree at most `q` in each
variable and does not vanish identically is nonzero at a tuple of elements moving `x` by at
most a bounded multiple of `R`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset Submodule MeasureTheory Module
open scoped TensorProduct Pointwise

section Abstract

variable {F G B W W' : Type*} [Field F] [Group G] [Ring B] [Algebra F B]
  [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

variable (F) in
/-- The `W`-valued functions of degree at most `q` in `ρ`. -/
def polyFun (ρ : G →* B) (q : ℕ) (W : Type*) [AddCommGroup W] [Module F W] :
    Submodule F (G → W) where
  carrier := {f | ∃ L : (⨂[F] _ : Fin q, Slot F B) →ₗ[F] W, ∀ g, L (wordRep F ρ q g) = f g}
  add_mem' := fun ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨L + L', fun g => by simp [hL, hL']⟩
  zero_mem' := ⟨0, fun _ => rfl⟩
  smul_mem' c _ := fun ⟨L, hL⟩ => ⟨c • L, fun g => by simp [hL]⟩

variable {ρ : G →* B} {q q' : ℕ} {f : G → W}

theorem mem_polyFun : f ∈ polyFun F ρ q W ↔
    ∃ L : (⨂[F] _ : Fin q, Slot F B) →ₗ[F] W, ∀ g, L (wordRep F ρ q g) = f g := Iff.rfl

theorem polyFun_congr {f' : G → W} (h : f ∈ polyFun F ρ q W) (e : ∀ g, f g = f' g) :
    f' ∈ polyFun F ρ q W := funext e ▸ h

theorem polyFun_map (h : f ∈ polyFun F ρ q W) (φ : W →ₗ[F] W') :
    (fun g => φ (f g)) ∈ polyFun F ρ q W' :=
  let ⟨L, hL⟩ := h; ⟨φ ∘ₗ L, fun g => by simp [hL]⟩

theorem polyFun_of_slot (hq : 1 ≤ q) (φ : Slot F B →ₗ[F] W) :
    (fun g => φ (slotRep F ρ g)) ∈ polyFun F ρ q W :=
  ⟨φ ∘ₗ PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin F q (Slot F B)).compLinearMap
    fun i => if (i : ℕ) = 0 then LinearMap.id else
      LinearMap.toSpanSingleton F _ 1 ∘ₗ LinearMap.fst F F _), fun g => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hq
    change φ (PiTensorProduct.lift _ (PiTensorProduct.tprod F fun _ : Fin (q + 1) =>
      slotRep F ρ g)) = _
    rw [PiTensorProduct.lift.tprod]
    simp [List.ofFn_succ, slotRep, Prod.one_eq_mk]⟩

theorem polyFun_pos (hq : 1 ≤ q) : (fun g => ρ g) ∈ polyFun F ρ q B :=
  polyFun_of_slot (ρ := ρ) hq slotPos

theorem polyFun_neg (hq : 1 ≤ q) : (fun g => ρ g⁻¹) ∈ polyFun F ρ q B :=
  polyFun_of_slot (ρ := ρ) hq slotNeg

theorem polyFun_const (w : W) : (fun _ => w) ∈ polyFun F ρ q W := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨PiTensorProduct.lift (MultilinearMap.constOfIsEmpty (RingHom.id F) _ w), fun g => ?_⟩
    change PiTensorProduct.lift _ (PiTensorProduct.tprod F fun _ : Fin 0 => slotRep F ρ g) = w
    rw [PiTensorProduct.lift.tprod]; rfl
  · exact polyFun_of_slot (ρ := ρ) hq (LinearMap.toSpanSingleton F W w ∘ₗ LinearMap.fst F F _)
      |> fun h => polyFun_congr h fun g => one_smul F w

theorem polyFun_prod (l : List (Slot F B →ₗ[F] B)) (hl : l.length ≤ q) :
    (fun g => (l.map fun φ => φ (slotRep F ρ g)).prod) ∈ polyFun F ρ q B :=
  exists_linear_prod ρ l hl

/-- Precomposition with a two-sided translation. -/
theorem polyFun_translate (h : f ∈ polyFun F ρ q W) (a b : G) :
    (fun g => f (a * g * b)) ∈ polyFun F ρ q W :=
  let ⟨L, hL⟩ := h
  ⟨L ∘ₗ PiTensorProduct.map fun _ =>
      LinearMap.mulRight F (slotRep F ρ b) ∘ₗ LinearMap.mulLeft F (slotRep F ρ a), fun g => by
    change _ = f (a * g * b)
    rw [← hL, LinearMap.comp_apply]
    congr 1
    change PiTensorProduct.map _ (PiTensorProduct.tprod F fun _ : Fin q => slotRep F ρ g) =
      PiTensorProduct.tprod F fun _ : Fin q => slotRep F ρ (a * g * b)
    simp⟩

/-- A function into a finite-dimensional space has degree `q` if all its coordinates do. -/
theorem polyFun_of_forall [FiniteDimensional F W]
    (h : ∀ ℓ : W →ₗ[F] F, (fun g => ℓ (f g)) ∈ polyFun F ρ q F) : f ∈ polyFun F ρ q W := by
  let b := Module.finBasis F W
  refine polyFun_congr (sum_mem (t := univ) fun i _ =>
    polyFun_map (h (b.coord i)) (LinearMap.toSpanSingleton F W (b i))) fun g => ?_
  simp [Finset.sum_apply, b.sum_repr]

theorem polyFun_pi {ι : Type*} [Fintype ι] {f : G → ι → W}
    (h : ∀ i, (fun g => f g i) ∈ polyFun F ρ q W) : f ∈ polyFun F ρ q (ι → W) := by
  classical
  refine polyFun_congr (sum_mem (t := univ) fun i _ =>
    polyFun_map (h i) (LinearMap.single F (fun _ => W) i)) fun g => ?_
  simp [Finset.sum_apply, Finset.univ_sum_single]

theorem polyFun_matrix {m n : Type*} [Fintype m] [Fintype n] {f : G → Matrix m n W}
    (h : ∀ i j, (fun g => f g i j) ∈ polyFun F ρ q W) : f ∈ polyFun F ρ q (Matrix m n W) :=
  polyFun_pi (f := fun g i j => f g i j) fun i => polyFun_pi (h i)

/-! ### Products -/

theorem polyFun_monomial (l : Fin q → Slot F B →ₗ[F] F) :
    (fun g => ∏ s, l s (slotRep F ρ g)) ∈ polyFun F ρ q F :=
  ⟨PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra F (Fin q) F).compLinearMap l),
    fun g => PiTensorProduct.lift.tprod _⟩

variable [FiniteDimensional F B]

theorem exists_monomials {f : G → F} (h : f ∈ polyFun F ρ q F) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → F) (l : ι → Fin q → Slot F B →ₗ[F] F),
      ∀ g, f g = ∑ i, a i * ∏ s, l i s (slotRep F ρ g) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨ι, _, a, l, hl⟩ := exists_forms_tprod L
  exact ⟨ι, _, a, l, fun g => (hL g).symm.trans (hl _)⟩

theorem polyFun_mul {f f' : G → F} (h : f ∈ polyFun F ρ q F) (h' : f' ∈ polyFun F ρ q' F) :
    (fun g => f g * f' g) ∈ polyFun F ρ (q + q') F := by
  obtain ⟨ι, _, a, l, hl⟩ := exists_monomials h
  obtain ⟨ι', _, a', l', hl'⟩ := exists_monomials h'
  refine polyFun_congr (sum_mem (t := (univ : Finset (ι × ι'))) fun p _ =>
    smul_mem _ (a p.1 * a' p.2) (polyFun_monomial (ρ := ρ) (Fin.append (l p.1) (l' p.2))))
    fun g => ?_
  simp only [hl, hl', sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem polyFun_mono (hq : q ≤ q') : polyFun F ρ q F ≤ polyFun F ρ q' F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact fun f h => polyFun_congr (polyFun_mul h (polyFun_const (q := d) 1)) fun g => mul_one _

theorem polyFun_mono' [FiniteDimensional F W] (hq : q ≤ q') (h : f ∈ polyFun F ρ q W) :
    f ∈ polyFun F ρ q' W := polyFun_of_forall fun ℓ => polyFun_mono hq (polyFun_map h ℓ)

theorem polyFun_fprod {ι : Type*} (s : Finset ι) {f : ι → G → F} {d : ι → ℕ}
    (h : ∀ i ∈ s, f i ∈ polyFun F ρ (d i) F) :
    (fun g => ∏ i ∈ s, f i g) ∈ polyFun F ρ (∑ i ∈ s, d i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyFun_const (ρ := ρ) (q := 0) (1 : F)
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact polyFun_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem polyFun_pow {f : G → F} (h : f ∈ polyFun F ρ q F) (n : ℕ) :
    (fun g => f g ^ n) ∈ polyFun F ρ (n * q) F := by
  induction n with
  | zero => simpa using polyFun_const (ρ := ρ) (q := 0) (1 : F)
  | succ n ih =>
    rw [Nat.succ_mul]
    exact polyFun_congr (polyFun_mul ih h) fun g => (pow_succ _ _).symm

/-- The determinant of a matrix of functions of degree `q`. -/
theorem polyFun_det {n : Type*} [Fintype n] [DecidableEq n] {M : G → Matrix n n F}
    (h : ∀ i j, (fun g => M g i j) ∈ polyFun F ρ q F) :
    (fun g => (M g).det) ∈ polyFun F ρ (Fintype.card n * q) F := by
  have := sum_mem (t := (univ : Finset (Equiv.Perm n))) fun σ _ =>
    smul_mem _ ((Equiv.Perm.sign σ : ℤ) : F) (polyFun_fprod univ fun i _ => h (σ i) i)
  rw [sum_const, card_univ, smul_eq_mul] at this
  refine polyFun_congr this fun g => ?_
  simp [det_apply', Finset.sum_apply]

/-- A bilinear combination. -/
theorem polyFun_bilin {W'' : Type*} [AddCommGroup W''] [Module F W''] [FiniteDimensional F W]
    [FiniteDimensional F W'] (β : W →ₗ[F] W' →ₗ[F] W'') {f' : G → W'}
    (h : f ∈ polyFun F ρ q W) (h' : f' ∈ polyFun F ρ q' W') :
    (fun g => β (f g) (f' g)) ∈ polyFun F ρ (q + q') W'' := by
  let b := Module.finBasis F W
  let b' := Module.finBasis F W'
  refine polyFun_congr (sum_mem (t := (univ : Finset (_ × _))) fun p _ =>
    polyFun_map (polyFun_mul (polyFun_map h (b.coord p.1)) (polyFun_map h' (b'.coord p.2)))
      (LinearMap.toSpanSingleton F W'' (β (b p.1) (b' p.2)))) fun g => ?_
  conv_rhs => rw [← b.sum_repr (f g), ← b'.sum_repr (f' g)]
  simp only [Finset.sum_apply, Fintype.sum_prod_type, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, smul_smul, Basis.coord_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

theorem polyFun_mulB {f f' : G → B} (h : f ∈ polyFun F ρ q B) (h' : f' ∈ polyFun F ρ q' B) :
    (fun g => f g * f' g) ∈ polyFun F ρ (q + q') B := polyFun_bilin (LinearMap.mul F B) h h'

/-- Evaluation of a polynomial of total degree `d` at functions of degree `q`. -/
theorem polyFun_eval {σ : Type*} {f : σ → G → F} (h : ∀ i, f i ∈ polyFun F ρ q F)
    (p : MvPolynomial σ F) :
    (fun g => MvPolynomial.eval (fun i => f i g) p) ∈ polyFun F ρ (p.totalDegree * q) F := by
  refine polyFun_congr (sum_mem (t := p.support) fun m hm => smul_mem _ (p.coeff m)
    (polyFun_mono (q := ∑ i ∈ m.support, m i * q) ?_
      (polyFun_fprod m.support fun i _ => polyFun_pow (h i) (m i)))) fun g => ?_
  · rw [← sum_mul]; exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hm)
  · simp [Finset.sum_apply, MvPolynomial.eval_eq, Finsupp.prod]

/-! ### Escape -/

/-- A function of degree `q` nonzero somewhere is nonzero at a short product. -/
theorem exists_pow_of_polyFun {S : Set G} (h1 : (1 : G) ∈ S) {n : ℕ}
    (hn : finrank F (envTop F (wordRep F ρ q)) ≤ n)
    (hS : env F (wordRep F ρ q) S = envTop F (wordRep F ρ q))
    (h : f ∈ polyFun F ρ q W) (hne : ∃ g, f g ≠ 0) : ∃ g ∈ S ^ n, f g ≠ 0 := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨g₀, h₀⟩ := hne
  simpa only [hL] using exists_pow_of_linear h1 hn hS L (g₀ := g₀) (by rwa [hL])

/-- A function on tuples, of degree `q` in each variable, that is nonzero somewhere is nonzero
at a tuple of short products. -/
theorem exists_tuple_of_polyFun {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set G}
    (h1 : (1 : G) ∈ S) {n : ℕ} (hn : finrank F (envTop F (wordRep F ρ q)) ≤ n)
    (hS : env F (wordRep F ρ q) S = envTop F (wordRep F ρ q)) {f : (ι → G) → W}
    (h : ∀ v i, (fun g => f (Function.update v i g)) ∈ polyFun F ρ q W) (hne : ∃ v, f v ≠ 0) :
    ∃ v : ι → G, (∀ i, v i ∈ S ^ n) ∧ f v ≠ 0 := by
  suffices ∀ s : Finset ι, ∃ v : ι → G, (∀ i ∈ s, v i ∈ S ^ n) ∧ f v ≠ 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => obtain ⟨v, hv⟩ := hne; exact ⟨v, by simp, hv⟩
  | insert i s _ ih =>
    obtain ⟨v, hv, hf⟩ := ih
    obtain ⟨g, hg, hfg⟩ := exists_pow_of_polyFun h1 hn hS (h v i) ⟨v i, by simpa using hf⟩
    refine ⟨_, fun j hj => ?_, hfg⟩
    by_cases e : j = i
    · subst e; simpa using hg
    · rw [Function.update_of_ne e]; exact hv j ((mem_insert.1 hj).resolve_left e)

/-- Fullness of an envelope passes to lower degree. -/
theorem env_wordRep_eq_top_of_le {S : Set G} (hq : q ≤ q')
    (hS : env F (wordRep F ρ q') S = envTop F (wordRep F ρ q')) :
    env F (wordRep F ρ q) S = envTop F (wordRep F ρ q) := by
  refine le_antisymm env_le_envTop (span_le.2 ?_)
  rintro _ ⟨g₀, rfl⟩
  by_contra hn
  obtain ⟨ℓ, hℓ, hW⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨L, hL⟩ := polyFun_mono (ρ := ρ) hq (show (fun g => ℓ (wordRep F ρ q g)) ∈ polyFun F ρ q F from
    ⟨ℓ, fun _ => rfl⟩)
  have : envTop F (wordRep F ρ q') ≤ LinearMap.ker L := by
    rw [← hS, env, span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, ← mem_bot F, ← hW]
    exact ⟨_, subset_span ⟨g, hg, rfl⟩, rfl⟩
  exact hℓ ((hL g₀).symm.trans (this (mem_envTop g₀)))

end Abstract

/-! ### Good points -/

section Good

open ThinPart Shared

variable {A : Amb} {P : Arith A} (r : Rat P)

/-- The length of the products needed at a good point for degree `q`. -/
def goodLen (A : Amb) (q : ℕ) : ℕ := wordDim (A.n * A.n) q

theorem finrank_tens_le (q : ℕ) : finrank P.k (envTop P.k (r.tens q)) ≤ goodLen A q :=
  finrank_wordRep_le r.σ (by
    simpa [finrank_matrix] using Nat.mul_le_mul (dim_le_n P) (dim_le_n P)) q

theorem disp_le_of_mem_pow {R : ℝ} {x : A.G} {n : ℕ} {g : P.Γ} (hg : g ∈ P.short R x ^ n) :
    A.disp g x ≤ n * R :=
  letI := A.pdist
  dst_smul_pow_le (Γ := P.Γ) (fun (g : P.Γ) x y => dst_mul_left (g : A.G) x y) (fun _ h => h) n g hg

theorem one_mem_short' {R : ℝ} (hR : 0 ≤ R) (x : A.G) : (1 : P.Γ) ∈ P.short R x :=
  @one_mem_short P.Γ _ _ A.pdist _ R hR x

/-- Good points for degree `q'` are good for every lower degree. -/
theorem good_anti {q q' : ℕ} (hq : q ≤ q') (R : ℝ) : r.good q' R ⊆ r.good q R :=
  fun _ hx => env_wordRep_eq_top_of_le hq hx

/-- **Escape at a good point.** A function on tuples that has degree at most `q` in each
variable and does not vanish identically on `Γ` is nonzero at a tuple of elements each moving
`x` by at most `goodLen A q * R`. -/
theorem exists_tuple_of_good {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module P.k W] {q : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : x ∈ r.good q R)
    {f : (ι → P.Γ) → W}
    (h : ∀ v i, (fun g => f (Function.update v i g)) ∈ polyFun P.k r.σ q W)
    (hne : ∃ v, f v ≠ 0) :
    ∃ v : ι → P.Γ, (∀ i, A.disp (v i) x ≤ goodLen A q * R) ∧ f v ≠ 0 := by
  obtain ⟨v, hv, hf⟩ := exists_tuple_of_polyFun (one_mem_short' hR x) (finrank_tens_le r q) hx h hne
  exact ⟨v, fun i => disp_le_of_mem_pow (hv i), hf⟩

/-- At a good point for positive degree there is a spanning family of short elements. -/
theorem exists_fam_of_good {q : ℕ} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : x ∈ r.good q R) :
    ∃ t : Fam P.D P.Γ, (∀ i, A.disp (t i) x ≤ (A.n * A.n : ℕ) * R) ∧
      OrbitGeom.disc (fun i => r.σ (t i)) ≠ 0 := by
  have hx1 : env P.k (r.tens 1) (P.short R x) = envTop P.k (r.tens 1) := good_anti r hq R hx
  obtain ⟨L, hL⟩ := polyFun_pos (F := P.k) (ρ := r.σ) (le_refl 1)
  have hdim : finrank P.k (envTop P.k r.σ) ≤ A.n * A.n := (Submodule.finrank_le _).trans (by
    simpa [finrank_matrix] using Nat.mul_le_mul (dim_le_n P) (dim_le_n P))
  have htop : env P.k r.σ (P.short R x) = ⊤ := by
    rw [eq_top_iff, ← r.span, span_le]
    rintro _ ⟨g, rfl⟩
    have hle : env P.k (r.tens 1) (P.short R x) ≤ (env P.k r.σ (P.short R x)).comap L := by
      rw [env, span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, mem_comap, hL]
      exact subset_span ⟨g, hg, rfl⟩
    have := hle (hx1 ▸ mem_envTop g)
    rwa [mem_comap, hL] at this
  rw [env_eq_span_pow (one_mem_short' hR x) hdim] at htop
  obtain ⟨b, hb, hd⟩ := OrbitGeom.exists_disc_ne_zero htop
  choose t ht htb using hb
  exact ⟨t, fun i => disp_le_of_mem_pow (ht i), by simpa only [htb] using hd⟩

/-- The volume bound of `TupleVolC` for a spanning family in `Γ`. -/
theorem exists_vol_fam (A : Amb) (htv : TupleVolC A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Arith A) (r : Rat P) (t : Fam P.D P.Γ), OrbitGeom.disc (fun i => r.σ (t i)) ≠ 0 →
      ∀ R : ℝ, 0 ≤ R →
        (∀ x ∈ moved (fun g : P.Γ => (g : A.G)) t R, ∀ y ∈ moved (fun g : P.Γ => (g : A.G)) t R,
          A.dst x y ≤ C * (R + P.deg)) ∧
        A.μ (moved (fun g : P.Γ => (g : A.G)) t R) ≤ ENNReal.ofReal (Real.exp (C * (R + P.deg))) := by
  obtain ⟨C, hC, H⟩ := htv
  exact ⟨C, hC, fun P r t hd => H P _ (fun i => t i) (fun i => ⟨r.aut _, r.real_eq _⟩)
    (fun i j => by rw [← map_mul]; exact r.integral _) hd⟩

end Good

end GapTheory
