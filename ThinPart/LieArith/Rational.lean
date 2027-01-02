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

public import ThinPart.LieArith.RealProj
public import ThinPart.LieArith.TraceInv

@[expose] public section

set_option linter.all false

/-!
# Rationality of elements of the adjoint group

Let `P` be a real projection of an absolutely simple Lie algebra over a number field `k` onto
a nonzero real semisimple Lie algebra.

* Every element of the connected adjoint group commutes with the action of `k`.
* If conjugation by such an element `u` carries the realizations of a spanning set of
  `M_D(k)` to realizations of matrices over `k`, then `u` itself is the realization of an
  automorphism of the Lie algebra over `k`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix Polynomial ThinPart

noncomputable section

variable {n : ℕ}

/-! ### The adjoint group -/

theorem preserves_of_mem_adjointGroup {c : Bracket n ℝ} {u : GL (Fin n) ℝ}
    (hu : u ∈ AdjointGroup c) : PreservesBracket c (u : Mat n ℝ) :=
  ((Subgroup.closure_le (autGroup c)).2 (connectedComponentIn_subset _ _)) hu

/-- Conjugation by a unit. -/
def cju {R : Type*} [CommRing R] {m : ℕ} (u : (Matrix (Fin m) (Fin m) R)ˣ)
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  u * A * (u⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ)

section Cju

variable {R : Type*} [CommRing R] {m : ℕ} (u : (Matrix (Fin m) (Fin m) R)ˣ)
  {A B : Matrix (Fin m) (Fin m) R}

theorem cju_mul : cju u (A * B) = cju u A * cju u B := by
  simp [cju, mul_assoc]

theorem cju_one : cju u 1 = 1 := by simp [cju]

theorem cju_add : cju u (A + B) = cju u A + cju u B := by simp [cju, mul_add, add_mul]

theorem cju_zero : cju u 0 = 0 := by simp [cju]

theorem cju_smul (r : R) : cju u (r • A) = r • cju u A := by simp [cju]

theorem cju_mul_left (v : (Matrix (Fin m) (Fin m) R)ˣ) : cju (u * v) A = cju u (cju v A) := by
  simp [cju, mul_assoc]

theorem cju_inv_cju : cju u⁻¹ (cju u A) = A := by simp [cju, ← mul_assoc]

theorem cju_cju_inv : cju u (cju u⁻¹ A) = A := by simp [cju, ← mul_assoc]

theorem cju_eq_self : cju u A = A ↔ Commute (u : Matrix (Fin m) (Fin m) R) A := by
  rw [cju, Units.mul_inv_eq_iff_eq_mul]; rfl

theorem cju_eq_iff : cju u A = B ↔ (u : Matrix (Fin m) (Fin m) R) * A = B * u :=
  Units.mul_inv_eq_iff_eq_mul _

/-- Conjugation as an algebra homomorphism. -/
def cjuHom : Matrix (Fin m) (Fin m) R →ₐ[R] Matrix (Fin m) (Fin m) R :=
  AlgHom.ofLinearMap
    { toFun := cju u
      map_add' := fun _ _ => cju_add u
      map_smul' := fun r _ => cju_smul u r }
    (cju_one u) fun _ _ => cju_mul u

theorem cjuHom_apply : cjuHom u A = cju u A := rfl

end Cju

theorem ad_mulVec_cju {R : Type} [CommRing R] {m : ℕ} {c : Bracket m R}
    {u : (Mat m R)ˣ} (hu : PreservesBracket c (u : Mat m R)) (x : Vec m R) :
    ad c ((u : Mat m R) *ᵥ x) = cju u (ad c x) := ad_mulVec_units hu x

/-- Conjugating a matrix that commutes with all adjoint operators by an automorphism gives
another such matrix. -/
theorem commute_cju_ad {R : Type} [CommRing R] {m : ℕ} {c : Bracket m R}
    {u : (Mat m R)ˣ} (hu : PreservesBracket c (u : Mat m R)) {X : Mat m R}
    (hX : ∀ y, Commute X (ad c y)) (y : Vec m R) : Commute (cju u X) (ad c y) := by
  have : y = (u : Mat m R) *ᵥ (((u⁻¹ : (Mat m R)ˣ) : Mat m R) *ᵥ y) := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [this, ad_mulVec_cju hu]
  exact (hX _).map (cjuHom u)

/-! ### Isolated roots of a separable polynomial -/

/-- The divided difference of a polynomial at two commuting matrices. -/
theorem exists_divDiff (p : ℚ[X]) : ∃ Q : Mat n ℝ → Mat n ℝ → Mat n ℝ,
    Continuous (Function.uncurry Q) ∧
    (∀ X Y, Commute X Y → aeval Y p - aeval X p = Q X Y * (Y - X)) ∧
    ∀ X, Q X X = aeval X (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q, h1, h2, h3⟩ := hp
    obtain ⟨Q', h1', h2', h3'⟩ := hq
    refine ⟨fun X Y => Q X Y + Q' X Y, h1.add h1', fun X Y h => ?_, fun X => ?_⟩
    · simp only [map_add, add_mul, ← h2 X Y h, ← h2' X Y h]; abel
    · simp only [map_add, h3, h3']
  | monomial d a =>
    refine ⟨fun X Y => (a : ℝ) • ∑ i ∈ range d, Y ^ i * X ^ (d - 1 - i), ?_,
      fun X Y h => ?_, fun X => ?_⟩
    · have : Continuous fun z : Mat n ℝ × Mat n ℝ => ∑ i ∈ range d, z.2 ^ i * z.1 ^ (d - 1 - i) :=
        continuous_finsetSum _ fun i _ =>
          (continuous_snd.pow i).matrix_mul (continuous_fst.pow _)
      exact this.const_smul (a : ℝ)
    · simp only [aeval_monomial, smul_mul_assoc, h.symm.geom_sum₂_mul, smul_sub,
        Algebra.algebraMap_eq_smul_one, one_mul, ← Rat.cast_smul_eq_qsmul ℝ]
    · simp only [← pow_add, derivative_monomial, aeval_monomial]
      have : ∀ i ∈ range d, X ^ (i + (d - 1 - i)) = X ^ (d - 1) := fun i hi => by
        rw [mem_range] at hi; congr 1; omega
      rw [sum_congr rfl this, sum_const, card_range, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_mul, mul_smul,
        Rat.cast_natCast, Nat.cast_smul_eq_nsmul]

/-- A root `X` of `p` at which `p'` is invertible is isolated among commuting roots. -/
theorem exists_isOpen_root {p : ℚ[X]} {X : Mat n ℝ} (hX : aeval X p = 0)
    (hd : IsUnit (aeval X (derivative p))) :
    ∃ U : Set (Mat n ℝ), IsOpen U ∧ X ∈ U ∧
      ∀ Y ∈ U, Commute X Y → aeval Y p = 0 → Y = X := by
  obtain ⟨Q, h1, h2, h3⟩ := exists_divDiff (n := n) p
  have hc : Continuous fun Y => (Q X Y).det :=
    (h1.comp (continuous_const.prodMk continuous_id)).matrix_det
  refine ⟨{Y | (Q X Y).det ≠ 0}, isOpen_ne_fun hc continuous_const, ?_, fun Y hY h hY0 => ?_⟩
  · change (Q X X).det ≠ 0
    rw [h3]; exact ((isUnit_iff_isUnit_det _).1 hd).ne_zero
  · have := h2 X Y h
    rw [hX, hY0, sub_zero] at this
    exact sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit hY)).mul_right_eq_zero.1
      this.symm)

/-- If `X` commutes with all adjoint operators and is a simple root of a rational polynomial,
then the connected adjoint group commutes with `X`. -/
theorem commute_of_mem_adjointGroup {c : Bracket n ℝ} {p : ℚ[X]} {X : Mat n ℝ}
    (hXc : ∀ y, Commute X (ad c y)) (hXX : ∀ M, (∀ y, Commute M (ad c y)) → Commute X M)
    (hX : aeval X p = 0) (hd : IsUnit (aeval X (derivative p)))
    {u : GL (Fin n) ℝ} (hu : u ∈ AdjointGroup c) : Commute (u : Mat n ℝ) X := by
  obtain ⟨U, hU, hXU, hiso⟩ := exists_isOpen_root hX hd
  have hcont : ∀ v : GL (Fin n) ℝ, Continuous fun w : GL (Fin n) ℝ => cju (v * w) X :=
    fun v => (Units.continuous_val.comp (continuous_const.mul continuous_id)).matrix_mul
      continuous_const |>.matrix_mul
        (Units.continuous_coe_inv.comp (continuous_const.mul continuous_id))
  let F : Set (GL (Fin n) ℝ) := {w | cju w X = X}
  have hF : IsClosed F := by
    have := hcont 1
    simp only [one_mul] at this
    exact isClosed_eq this continuous_const
  let V : Set (GL (Fin n) ℝ) := ⋃ v ∈ F, (fun w => cju (v⁻¹ * w) X) ⁻¹' U
  have hV : IsOpen V := isOpen_biUnion fun v _ => hU.preimage (hcont v⁻¹)
  have hFV : F ⊆ V := fun v hv => Set.mem_biUnion hv (by simpa [cju] using hXU)
  have hVF : ∀ w ∈ V, w ∈ autSet c → w ∈ F := fun w hw hwa => by
    obtain ⟨v, hv, hw⟩ := Set.mem_iUnion₂.1 hw
    have hv' : cju v X = X := hv
    have hvi : cju v⁻¹ X = X := by
      conv_lhs => rw [← hv']
      exact cju_inv_cju v
    have e : cju (v⁻¹ * w) X = cju v⁻¹ (cju w X) := cju_mul_left _ _
    have hwc := commute_cju_ad hwa hXc
    have hcom : Commute X (cju (v⁻¹ * w) X) := by
      rw [e]
      have := (hXX _ hwc).map (cjuHom v⁻¹)
      rwa [cjuHom_apply, cjuHom_apply, hvi] at this
    have hroot : aeval (cju (v⁻¹ * w) X) p = 0 := by
      have := aeval_algHom_apply ((cjuHom (v⁻¹ * w)).toRingHom.toRatAlgHom) X p
      rw [hX, map_zero] at this
      exact this
    have h4 := hiso (cju (v⁻¹ * w) X) hw hcom hroot
    rw [e] at h4
    change cju w X = X
    rw [← cju_cju_inv v (A := cju w X), h4, hv']
  have hsub : connectedComponentIn (autSet c) 1 ⊆ F := fun w hw => by
    by_contra hwF
    have h1 : (1 : GL (Fin n) ℝ) ∈ connectedComponentIn (autSet c) 1 :=
      mem_connectedComponentIn preserves_one
    obtain ⟨z, hz, hzV, hzF⟩ := isPreconnected_connectedComponentIn V Fᶜ hV hF.isOpen_compl
      (fun z _ => (em (z ∈ F)).imp_left fun h => hFV h) ⟨1, h1, hFV (by simp [F, cju])⟩ ⟨w, hw, hwF⟩
    exact hzF (hVF z hzV (connectedComponentIn_subset _ _ hz))
  let H : Subgroup (GL (Fin n) ℝ) :=
    { carrier := {w | Commute (w : Mat n ℝ) X}
      one_mem' := Commute.one_left X
      mul_mem' := fun ha hb => Commute.mul_left ha hb
      inv_mem' := fun {a} ha => Commute.units_inv_left ha }
  exact (Subgroup.closure_le H).2 (fun w hw => (cju_eq_self w).1 (hsub hw)) hu

/-! ### Rationality -/

namespace Proj

variable {k : Type} [Field k] {D : ℕ} {ck : Bracket D k} {c : Bracket n ℝ}
  {φ : Vec D k →+ Vec n ℝ} (P : Proj ck c φ)

/-- The connected adjoint group commutes with the action of `k`. -/
theorem commute_scal [NumberField k] {u : GL (Fin n) ℝ} (hu : u ∈ AdjointGroup c) (r : k) :
    Commute (u : Mat n ℝ) (P.scal r) := by
  have e : ∀ q : ℚ[X], aeval (P.scal r) q = P.scal (aeval r q) := fun q =>
    aeval_algHom_apply P.scal.toRatAlgHom r q
  refine commute_of_mem_adjointGroup (p := minpoly ℚ r) (P.commute_scal_ad r)
    (fun M hM => (P.commute_real (fun x => hM _) _).symm) (by rw [e, minpoly.aeval, map_zero])
    ?_ hu
  rw [e]
  exact (IsUnit.mk0 _ ((Algebra.IsSeparable.isSeparable ℚ r).aeval_derivative_ne_zero
    (minpoly.aeval ℚ r))).map P.scal

/-- If conjugation by `g` preserves the adjoint operators, it is induced by an automorphism
of the Lie algebra. -/
theorem _root_.LieArith.exists_aut_of_cju_ad {R : Type} [Field R] {m : ℕ} {c : Bracket m R}
    (hc : IsSemisimple c) (g : (Mat m R)ˣ) (hg : ∀ x, ∃ y, ad c y = cju g (ad c x)) :
    ∃ f : (Mat m R)ˣ, PreservesBracket c (f : Mat m R) ∧
      ∀ x, ad c ((f : Mat m R) *ᵥ x) = cju g (ad c x) := by
  obtain ⟨π, hπ⟩ := (adL c).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (ad_injective hc))
  have hπ' : ∀ x, π (ad c x) = x := LinearMap.congr_fun hπ
  let F : (Mat m R)ˣ → Mat m R := fun g =>
    LinearMap.toMatrix' (π ∘ₗ (cjuHom g).toLinearMap ∘ₗ adL c)
  have hF : ∀ g : (Mat m R)ˣ, (∀ x, ∃ y, ad c y = cju g (ad c x)) →
      ∀ x, ad c (F g *ᵥ x) = cju g (ad c x) := fun g hg x => by
    obtain ⟨y, hy⟩ := hg x
    change ad c (LinearMap.toMatrix' _ *ᵥ x) = _
    rw [LinearMap.toMatrix'_mulVec]
    change ad c (π (cju g (ad c x))) = _
    rw [← hy, hπ']
  have hg' : ∀ x, ∃ y, ad c y = cju g⁻¹ (ad c x) := by
    -- surjectivity of the map induced by `g`
    have hinj : Function.Injective (F g).mulVec := fun x y h => by
      have := congrArg (fun z => cju g⁻¹ (ad c z)) h
      simp only [hF g hg, cju_inv_cju] at this
      exact ad_injective hc this
    intro x
    obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 (mulVec_injective_iff_isUnit.1 hinj) x
    exact ⟨y, by rw [hF g hg, cju_inv_cju]⟩
  have h1 : F g * F g⁻¹ = 1 := toLin'.injective (LinearMap.ext fun x => ad_injective hc (by
    simp only [toLin'_apply, ← mulVec_mulVec, one_mulVec, hF g hg, hF _ hg', cju_cju_inv]))
  have h2 : F g⁻¹ * F g = 1 := mul_eq_one_comm.1 h1
  refine ⟨⟨F g, F g⁻¹, h1, h2⟩, fun x y => ad_injective hc ?_, hF g hg⟩
  change ad c (F g *ᵥ _) = ad c (br c (F g *ᵥ x) (F g *ᵥ y))
  rw [hF g hg, ad_br hc, ad_br hc, hF g hg, hF g hg, ← cju_mul, ← cju_mul]
  simp [cju, mul_sub, sub_mul]

/-- **Rationality.** Let `u` be an automorphism of the real Lie algebra commuting with the
action of `k`. If conjugation by `u` carries the realizations of a spanning subset of
`M_D(k)` to realizations of matrices over `k`, then `u` is the realization of an automorphism
of the Lie algebra over `k`. -/
theorem exists_aut_of_span (hn : 0 < n) (hc : IsSemisimple c) {u : GL (Fin n) ℝ}
    (hu : PreservesBracket c (u : Mat n ℝ)) (hk : ∀ r, Commute (u : Mat n ℝ) (P.scal r))
    {S : Set (Mat D k)} (hS : Submodule.span k S = ⊤)
    (hSu : ∀ a ∈ S, ∃ b, cju u (P.real a) = P.real b) :
    ∃ f : (Mat D k)ˣ, PreservesBracket ck (f : Mat D k) ∧ P.real f = u := by
  have hinj := P.real_injective hn
  let W : Submodule k (Mat D k) :=
    { carrier := {a | ∃ b, cju u (P.real a) = P.real b}
      zero_mem' := ⟨0, by rw [map_zero, cju_zero]⟩
      add_mem' := by
        rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
        exact ⟨b + b', by rw [map_add, map_add, cju_add, hb, hb']⟩
      smul_mem' := by
        rintro r a ⟨b, hb⟩
        refine ⟨r • b, ?_⟩
        rw [P.real_smul, P.real_smul, cju_mul, hb, (cju_eq_self u).2 (hk r)] }
  have hall : ∀ a, ∃ b, cju u (P.real a) = P.real b := fun a =>
    (Submodule.span_le (p := W)).2 hSu (hS ▸ Submodule.mem_top)
  choose α hα using hall
  let α' : Mat D k →ₐ[k] Mat D k := AlgHom.ofLinearMap
    { toFun := α
      map_add' := fun a b => hinj (by rw [map_add, ← hα, ← hα, ← hα, map_add, cju_add])
      map_smul' := fun r a => hinj (by
        rw [RingHom.id_apply, P.real_smul, ← hα, ← hα, P.real_smul, cju_mul,
          (cju_eq_self u).2 (hk r)]) }
    (hinj (by change P.real (α 1) = _; rw [← hα, map_one, cju_one]))
    fun a b => hinj (by
      change P.real (α (a * b)) = P.real (α a * α b)
      rw [map_mul, ← hα, ← hα, ← hα, map_mul, cju_mul])
  obtain ⟨g, hg⟩ := exists_conj_of_algHom α'
  have hg2 : ∀ a, P.real (cju g a) = cju u (P.real a) := fun a => by
    rw [hα]; exact congrArg P.real (hg a).symm
  have had : ∀ x, ∃ y, ad ck y = cju g (ad ck x) := fun x => by
    refine P.mem_of_real_mem hn (W := LinearMap.range (adL ck)) ?_
    rw [hg2, P.real_ad, ← ad_mulVec_cju hu]
    refine P.induction (p := fun v => ad c v ∈ Submodule.span ℝ
      (P.real '' (LinearMap.range (adL ck) : Set (Mat D k)))) (fun y => ?_) ?_ ?_ ?_ _
    · exact Submodule.subset_span ⟨_, ⟨y, rfl⟩, P.real_ad y⟩
    · rw [ad_zero]; exact zero_mem _
    · intro v w hv hw; rw [ad_add]; exact add_mem hv hw
    · intro r v hv; rw [ad_smul]; exact Submodule.smul_mem _ r hv
  obtain ⟨f, hf, hfg⟩ := exists_aut_of_cju_ad P.simple.2.1 g had
  refine ⟨f, hf, P.ext fun x => ?_⟩
  have : P.real (ad ck ((f : Mat D k) *ᵥ x)) = cju u (P.real (ad ck x)) := by rw [hfg, hg2]
  rw [P.real_ad, P.real_ad, ← ad_mulVec_cju hu] at this
  rw [P.real_mulVec]
  exact ad_injective hc this

/-- Rationality for elements of the connected adjoint group. -/
theorem exists_aut [NumberField k] (hn : 0 < n) (hc : IsSemisimple c) (u : AdjointGroup c)
    {S : Set (Mat D k)} (hS : Submodule.span k S = ⊤)
    (hSu : ∀ a ∈ S, ∃ b, mat u * P.real a = P.real b * mat u) :
    ∃ f : (Mat D k)ˣ, PreservesBracket ck (f : Mat D k) ∧ P.real f = mat u :=
  P.exists_aut_of_span hn hc (preserves_of_mem_adjointGroup u.2) (P.commute_scal u.2) hS
    fun a ha => (hSu a ha).imp fun _ h => (cju_eq_iff _).2 h

/-- The matrices over `k` realized by elements of `H`. -/
def lifts (H : Set (AdjointGroup c)) : Set (Mat D k) := {a | ∃ h ∈ H, P.real a = mat h}

/-- Let every element of `H` be rational. If the elements of `H` that `u` conjugates into `H`
span `M_D(k)`, then `u` is rational. -/
theorem exists_aut_of_lifts [NumberField k] (hn : 0 < n) (hc : IsSemisimple c)
    {H : Set (AdjointGroup c)} (hH : ∀ h ∈ H, ∃ a, P.real a = mat h) (u : AdjointGroup c)
    (hS : Submodule.span k (P.lifts {h | h ∈ H ∧ u * h * u⁻¹ ∈ H}) = ⊤) :
    ∃ f : (Mat D k)ˣ, PreservesBracket ck (f : Mat D k) ∧ P.real f = mat u := by
  refine P.exists_aut hn hc u hS ?_
  rintro a ⟨h, ⟨-, h2⟩, ha⟩
  obtain ⟨b, hb⟩ := hH _ h2
  refine ⟨b, ?_⟩
  rw [ha, hb]
  change mat (u * h) = mat (u * h * u⁻¹ * u)
  rw [inv_mul_cancel_right]

/-- The representation over `k` of a group of rational elements. -/
def liftHom (hn : 0 < n) {Γ : Type*} [Group Γ] (j : Γ →* AdjointGroup c)
    (hj : ∀ γ, ∃ a, P.real a = mat (j γ)) : Γ →* Mat D k where
  toFun γ := (hj γ).choose
  map_one' := P.real_injective hn (by rw [(hj 1).choose_spec, map_one, map_one]; rfl)
  map_mul' γ δ := P.real_injective hn (by
    rw [map_mul P.real, (hj _).choose_spec, (hj γ).choose_spec, (hj δ).choose_spec, map_mul]
    rfl)

theorem real_liftHom (hn : 0 < n) {Γ : Type*} [Group Γ] (j : Γ →* AdjointGroup c)
    (hj : ∀ γ, ∃ a, P.real a = mat (j γ)) (γ : Γ) : P.real (P.liftHom hn j hj γ) = mat (j γ) :=
  (hj γ).choose_spec

/-- **Rationality of a commensurating overgroup.** Let `H` be a set of rational elements. If
for each `γ ∈ Γ` the elements of `H` conjugated into `H` by `γ` span `M_D(k)`, then `Γ` acts
on `k^D` by automorphisms of the Lie algebra, compatibly with its action on `ℝ^n`. -/
theorem exists_liftHom [NumberField k] (hn : 0 < n) (hc : IsSemisimple c)
    {H : Set (AdjointGroup c)} (hH : ∀ h ∈ H, ∃ a, P.real a = mat h)
    (Γ : Subgroup (AdjointGroup c))
    (hS : ∀ γ ∈ Γ, Submodule.span k (P.lifts {h | h ∈ H ∧ γ * h * γ⁻¹ ∈ H}) = ⊤) :
    ∃ σ : Γ →* Mat D k, (∀ γ, P.real (σ γ) = mat (γ : AdjointGroup c)) ∧
      ∀ γ, PreservesBracket ck (σ γ) := by
  have h : ∀ γ : Γ, ∃ a, P.real a = mat (Γ.subtype γ) := fun γ =>
    let ⟨f, _, hf⟩ := P.exists_aut_of_lifts hn hc hH γ (hS γ γ.2); ⟨f, hf⟩
  refine ⟨P.liftHom hn Γ.subtype h, P.real_liftHom hn _ h, fun γ => ?_⟩
  obtain ⟨f, hf, e⟩ := P.exists_aut_of_lifts hn hc hH γ (hS γ γ.2)
  rwa [P.real_injective hn ((P.real_liftHom hn _ h γ).trans e.symm)]

end Proj

end

end LieArith
