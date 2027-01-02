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

public import ThinPart.LieArith.TorDisc
public import ThinPart.LieArith.Nodes
public import ThinPart.OrbitGeom.Places

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # Rational points and rational characters of the torus -/

open OrbitGeom (qbas qdual sum_emb_mul_emb)

/-- The indicator of the Cartan coordinates. -/
def RSys.chi (S : RSys) {F : Type} [CommRing F] : S.Ix → F
  | .inl _ => 1
  | .inr _ => 0

theorem RSys.evI_eq' (S : RSys) {F : Type} [CommRing F] (t : Fin S.r → F) (a : S.Ix) :
    S.evI t a = ∑ j, (S.wt a j : F) * t j := by
  rcases a with a | i
  · simp [RSys.evI, RSys.wt]
  · rfl

/-- The value of a weight on the Cartan coordinates. -/
def wform {S : RSys} {D : ℕ} {F : Type} [CommRing F] (B : DBas S.Ix D F) (w : Fin S.r → ℤ) :
    Vec D F →ₗ[F] F := ∑ j, (w j : F) • B.co (.inl j)

theorem wform_apply {S : RSys} {D : ℕ} {F : Type} [CommRing F] (B : DBas S.Ix D F)
    (w : Fin S.r → ℤ) (x : Vec D F) : wform B w x = ∑ j, (w j : F) * B.co (.inl j) x := by
  simp [wform]

theorem wform_sum {S : RSys} {D : ℕ} {F : Type} [CommRing F] (B : DBas S.Ix D F) {ι : Type}
    (s : Finset ι) (w : ι → Fin S.r → ℤ) (x : Vec D F) :
    wform B (∑ i ∈ s, w i) x = ∑ i ∈ s, wform B (w i) x := by
  simp only [wform_apply, Finset.sum_apply, Int.cast_sum, sum_mul]
  exact sum_comm

theorem wform_chi {S : RSys} {D : ℕ} {F : Type} [CommRing F] (B : DBas S.Ix D F)
    (w : Fin S.r → ℤ) (x : Vec D F) : wform B w (B.dg S.chi *ᵥ x) = wform B w x := by
  simp [wform_apply, RSys.chi]

theorem wform_v {S : RSys} {D : ℕ} {F : Type} [CommRing F] (B : DBas S.Ix D F)
    (w : Fin S.r → ℤ) (j : Fin S.r) : wform B w (B.v (.inl j)) = w j := by
  simp [wform_apply]

theorem RFr.dg_chi {S : RSys} {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)
    (x : Vec D F) : R.dg S.chi *ᵥ x = R.cart fun j => R.co (.inl j) x :=
  R.toDBas.ext fun a => by rcases a with a | a <;> simp [RSys.chi]

theorem RFr.dg_chi_cart {S : RSys} {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)
    (t : Fin S.r → F) : R.dg S.chi *ᵥ R.cart t = R.cart t := by
  rw [R.dg_chi]; simp

theorem sum_dot' {ι : Type} {r : ℕ} (T : Finset ι) (a : ι → Fin r → ℤ) (w : Fin r → ℤ) :
    (∑ l ∈ T, a l) ⬝ᵥ w = ∑ l ∈ T, a l ⬝ᵥ w := by
  simp only [dotProduct, Finset.sum_apply, sum_mul]; exact sum_comm

/-- The norm of a unit squares to one. -/
theorem prod_emb_sq {k : Type} [Field k] [NumberField k] {u : k} (h1 : IsIntegral ℤ u)
    (h2 : IsIntegral ℤ u⁻¹) (h0 : u ≠ 0) : ∏ σ : k →+* ℂ, σ u ^ 2 = 1 := by
  let a : NumberField.RingOfIntegers k := ⟨u, h1⟩
  let b : NumberField.RingOfIntegers k := ⟨u⁻¹, h2⟩
  have hab : a * b = 1 := NumberField.RingOfIntegers.coe_injective (mul_inv_cancel₀ h0)
  have hn : IsUnit (Algebra.norm ℤ a) := (IsUnit.of_mul_eq_one _ hab).map _
  have hp : ∏ σ : k →+* ℂ, σ u = ((Algebra.norm ℤ a : ℤ) : ℂ) := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ u
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ) (fun σ => σ u) (fun σ => σ u)
      fun _ => rfl, ← this]
    have e : ((Algebra.norm ℤ a : ℤ) : ℚ) = Algebra.norm ℚ u := Algebra.coe_norm_int a
    rw [← e]; simp
  rw [prod_pow, hp]
  rcases Int.isUnit_iff.1 hn with h | h <;> simp [h]

namespace GTor
variable {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L] {c : Bracket D k}
  {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

/-- The value of a basis weight at `g`. -/
def lamI (a : G.S.Ix) : L := (RFr.tor G.z a : Lˣ)

theorem trace_powI (n : ℕ) : algebraMap k L (g ^ n).trace = ∑ a, G.lamI a ^ n := by
  rw [AddMonoidHom.map_trace (algebraMap k L), Matrix.map_pow, G.eq, RFr.coe_T,
    G.R.dg_pow, G.R.trace_dg]
  rfl

variable [FiniteDimensional k L] [IsGalois k L]

/-- The projector onto the Cartan subalgebra is rational. -/
theorem exists_proj : ∃ Q : Mat D k, Q.map (algebraMap k L) = G.R.dg G.S.chi := by
  refine exists_down fun σ => G.R.mat_ext ?_
  have key : ∀ x, (G.R.dg G.S.chi).map (σ : L →+* L) *ᵥ (σ ∘ x) = σ ∘ (G.R.dg G.S.chi *ᵥ x) :=
    fun x => map_mulVec' (σ : L →+* L) _ _
  rintro (j | i)
  · obtain ⟨t, ht⟩ := (G.tr σ).cart' j
    rw [tr_f] at ht
    change _ *ᵥ G.R.h j = _ *ᵥ G.R.h j
    rw [← ht, key, G.R.dg_chi_cart, ht, ← G.R.cart_single, G.R.dg_chi_cart]
  · obtain ⟨l, rfl⟩ := (G.tr σ).perm.surjective i
    obtain ⟨u, hu, e⟩ := (G.tr σ).rt_spec l
    rw [tr_f] at e
    have h1 := key (G.R.e l)
    have h0 : ∀ l, G.R.dg G.S.chi *ᵥ G.R.e l = 0 := fun l => by simp [RSys.chi]
    rw [e, h0, mulVec_smul, show (σ ∘ (0 : Vec D L)) = 0 from comp_zero' (σ : L →+* L),
      smul_eq_zero] at h1
    change _ *ᵥ G.R.e _ = _ *ᵥ G.R.e _
    rw [h0]; exact h1.resolve_left hu

/-- The projector onto the Cartan subalgebra. -/
def Q : Mat D k := G.exists_proj.choose

theorem Q_map : G.Q.map (algebraMap k L) = G.R.dg G.S.chi := G.exists_proj.choose_spec

variable {τ : L →+* ℂ} {σ : k →+* ℂ}

/-- The basis at a complex embedding. -/
def bas (τ : L →+* ℂ) : DBas G.S.Ix D ℂ := G.R.toDBas.map τ

theorem map_map (hτ : τ.comp (algebraMap k L) = σ) (a : Mat D k) :
    (a.map (algebraMap k L)).map τ = a.map σ := by subst hτ; rfl

theorem comp_comp (hτ : τ.comp (algebraMap k L) = σ) (x : Vec D k) :
    τ ∘ (algebraMap k L ∘ x) = σ ∘ x := by subst hτ; rfl

theorem bas_chi (τ : L →+* ℂ) : (G.bas τ).dg G.S.chi = (G.R.dg G.S.chi).map τ := by
  rw [← G.R.map_dg]; congr 1; ext (a | a) <;> simp [RSys.chi]

theorem wform_Q (hτ : τ.comp (algebraMap k L) = σ) (w : Fin G.S.r → ℤ) (y : Vec D k) :
    wform (G.bas τ) w (σ ∘ (G.Q *ᵥ y)) = wform (G.bas τ) w (σ ∘ y) := by
  rw [← map_mulVec', ← map_map hτ, G.Q_map, ← bas_chi, wform_chi]

theorem ad_Q (hτ : τ.comp (algebraMap k L) = σ) (y : Vec D k) :
    (ad c (G.Q *ᵥ y)).map σ = (G.bas τ).dg fun a => wform (G.bas τ) (G.S.wt a) (σ ∘ y) := by
  obtain ⟨u, hu⟩ : ∃ u, algebraMap k L ∘ (G.Q *ᵥ y) = G.R.cart u :=
    ⟨_, by rw [← map_mulVec', G.Q_map, G.R.dg_chi]⟩
  simp only [← G.wform_Q hτ _ y]
  rw [← map_map hτ, ← ad_map, hu, G.R.ad_cart, ← G.R.map_dg, ← comp_comp hτ, hu,
    ← G.R.map_cart]
  change (G.R.map τ).dg _ = (G.R.map τ).dg _
  congr 1
  ext a
  simp only [Function.comp_apply, wform_apply, RSys.evI_eq', map_sum, map_mul, map_intCast]
  exact sum_congr rfl fun j _ => congrArg _ ((G.R.map τ).co_cart_inl (τ ∘ u) j).symm

end GTor

/-- A sum of forms at distinct embeddings vanishes only if each form does. -/
theorem eq_zero_of_sum_forms {D : ℕ} {k : Type} [Field k] [NumberField k] {κ : Type}
    [Fintype κ] [DecidableEq κ] (σ : κ → k →+* ℂ) (hσ : Function.Injective σ)
    (l : κ → Vec D ℂ →ₗ[ℂ] ℂ) (h : ∀ y : Vec D k, ∑ p, l p (σ p ∘ y) = 0) (p : κ)
    (x : Vec D ℂ) : l p x = 0 := by
  classical
  have h1 : ∀ y : Vec D k, l p (σ p ∘ y) = 0 := fun y => by
    have : ∑ i, σ p (qdual k i) * ∑ q, l q (σ q ∘ (qbas k i • y)) = 0 := by simp [h]
    simp only [comp_smul', map_smul, smul_eq_mul, mul_sum] at this
    rw [sum_comm] at this
    have e : ∀ q, ∑ i, σ p (qdual k i) * (σ q (qbas k i) * l q (σ q ∘ y)) =
        (if q = p then 1 else 0) * l q (σ q ∘ y) := fun q => by
      have := sum_emb_mul_emb (σ p) (σ q)
      simp only [hσ.eq_iff] at this
      rw [← this, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simpa [e] using this
  rw [pi_eq_sum_univ' x, map_sum]
  refine sum_eq_zero fun i _ => ?_
  have := h1 (Pi.single i 1)
  rw [comp_single] at this
  rw [map_smul, this, smul_zero]

/-! ### Tuples of weights -/

/-- A tuple listing each element of `O` twice, padded with `a₀`. -/
theorem exists_tuple_twice {α : Type} [Fintype α] {M : ℕ} (O : Finset α)
    (hM : 2 * O.card ≤ M) (a₀ : α) : ∃ f : Fin M → α,
      ∀ {N : Type} [CommMonoid N] (v : α → N), v a₀ = 1 → ∏ i, v (f i) = (∏ a ∈ O, v a) ^ 2 := by
  classical
  have hc : Fintype.card (O × Fin 2) ≤ Fintype.card (Fin M) := by
    simpa [mul_comm] using hM
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => if h : ∃ p, e p = i then h.choose.1 else a₀, fun v hv => ?_⟩
  rw [← Fintype.prod_of_injective e e.injective (fun p => v p.1) _ (fun i hi => ?_)
    fun p => ?_]
  · rw [Fintype.prod_prod_type]
    simp [prod_pow, prod_attach O v]
  · simp [show ¬ ∃ p, e p = i from hi, hv]
  · have h : ∃ q, e q = e p := ⟨p, rfl⟩
    simp [h, e.injective h.choose_spec]

namespace GTor
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L] {c : Bracket D k}
  {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

/-- The torus has no nonzero rational coweight. -/
def Aniso : Prop := ∀ w : Fin G.S.r → ℤ, (∀ σ i, G.S.ev w (G.π σ i) = G.S.ev w i) → w = 0

/-- An isotropic torus has a nonzero rational sum of roots. -/
theorem exists_rat_char (hg : IsIntegral ℤ g) (h : ¬ G.Aniso) :
    ∃ (O : Finset (Fin G.S.m)) (u : k), (∑ l ∈ O, (G.S.A l : Fin G.S.r → ℤ)) ≠ 0 ∧
      algebraMap k L u = ∏ l ∈ O, G.lam l ∧ ∏ σ : k →+* ℂ, σ u ^ 2 = 1 := by
  classical
  unfold Aniso at h
  push Not at h
  obtain ⟨w, hw, hw0⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  let O : Finset (Fin G.S.m) := univ.image fun σ => G.π σ (G.S.s j)
  have hO : ∀ σ l, G.π σ l ∈ O ↔ l ∈ O := fun σ l => by
    simp only [O, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨σ⁻¹ * ρ, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hρ, map_inv]; simp
    · rintro ⟨ρ, rfl⟩
      exact ⟨σ * ρ, by rw [map_mul]; rfl⟩
  have hprod : ∀ {N : Type} [CommMonoid N] (v : Fin G.S.m → N) (σ : L ≃ₐ[k] L),
      ∏ l ∈ O, v (G.π σ l) = ∏ l ∈ O, v l := fun v σ =>
    prod_equiv (G.π σ) (fun l => (hO σ l).symm) fun _ _ => rfl
  obtain ⟨u, hu⟩ : ∃ u, algebraMap k L u = ∏ l ∈ O, G.lam l :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
      rw [map_prod, ← hprod G.lam σ]
      exact prod_congr rfl fun l _ => (G.lam_π σ l).symm
  have hint : ∀ l, IsIntegral ℤ (G.lam l) := fun l =>
    isIntegral_of_eig hg (G.R.e_ne_zero l) (G.g_e l)
  have hdown : ∀ v : k, IsIntegral ℤ (algebraMap k L v) → IsIntegral ℤ v := fun v hv =>
    (isIntegral_algHom_iff (algebraMap k L).toIntAlgHom (algebraMap k L).injective).1 hv
  refine ⟨O, u, fun h0 => ?_, hu, prod_emb_sq (hdown _ ?_) (hdown _ ?_) fun h0 => ?_⟩
  · have : ∑ l ∈ O, G.S.ev w l = 0 := by
      change ∑ l ∈ O, (G.S.A l : Fin G.S.r → ℤ) ⬝ᵥ w = 0
      have h3 := sum_dot' O G.S.A w
      rw [h0, zero_dotProduct] at h3
      exact h3.symm
    have e : ∀ l ∈ O, G.S.ev w l = w j := fun l hl => by
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hl
      rw [hw, RSys.ev_s]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul] at this
    have hne : O.card ≠ 0 := (card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ 1)⟩).ne'
    exact hj ((mul_eq_zero.1 this).resolve_left (by exact_mod_cast hne))
  · rw [hu]; exact IsIntegral.prod _ fun l _ => hint l
  · rw [map_inv₀, hu, ← prod_inv_distrib]
    exact IsIntegral.prod _ fun l _ => G.lam_neg l ▸ hint _
  · rw [h0, map_zero] at hu
    exact prod_ne_zero_iff.2 (fun l _ => Units.ne_zero _) hu.symm

/-! ### The test -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] (τ : κ → L →+* ℂ) (M : ℕ)

/-- The value of a tuple at `g`. -/
def nu (f : κ × Fin M → G.S.Ix) : ℂ := ∏ p, τ p.1 (G.lamI (f p))

/-- The weight of a tuple at one embedding. -/
def cw (f : κ × Fin M → G.S.Ix) (p : κ) : Fin G.S.r → ℤ := ∑ i, G.S.wt (f (p, i))

theorem nu_eq (f : κ × Fin M → G.S.Ix) :
    G.nu τ M f = ∏ p, τ p ((mono G.z (G.cw M f p) : Lˣ) : L) := by
  rw [nu, Fintype.prod_prod_type]
  simp [cw, mono_sum, lamI, RFr.tor]

/-- The infinitesimal value of a tuple. -/
def Lam (f : κ × Fin M → G.S.Ix) : Vec D k →+ ℂ :=
  AddMonoidHom.mk' (fun y => ∑ p, wform (G.bas (τ p)) (G.cw M f p)
    ((τ p).comp (algebraMap k L) ∘ y)) fun x y => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← map_add]; congr 1; ext i; simp

theorem Lam_apply (f : κ × Fin M → G.S.Ix) (y : Vec D k) : G.Lam τ M f y =
    ∑ p, ∑ i, wform (G.bas (τ p)) (G.S.wt (f (p, i))) ((τ p).comp (algebraMap k L) ∘ y) := by
  simp [Lam, cw, wform_sum]

variable {τ M}

theorem nu_eq_one (hτ : Function.Injective fun p => (τ p).comp (algebraMap k L))
    {f : κ × Fin M → G.S.Ix} (h : ∀ y, G.Lam τ M f y = 0) : G.nu τ M f = 1 := by
  have : ∀ p, G.cw M f p = 0 := fun p => funext fun j => by
    have := eq_zero_of_sum_forms _ hτ (fun p => wform (G.bas (τ p)) (G.cw M f p)) h p
      ((G.bas (τ p)).v (.inl j))
    rw [wform_v] at this
    exact_mod_cast this
  simp [nu_eq, this]

theorem exists_nu_eq_one (hg : IsIntegral ℤ g) (hr : 0 < G.S.r) (hM : 2 * G.S.m ≤ M)
    (e : κ ≃ (k →+* ℂ)) (he : ∀ p, (τ p).comp (algebraMap k L) = e p) (h : ¬ G.Aniso) :
    ∃ f, G.nu τ M f = 1 ∧ ∃ y, G.Lam τ M f y ≠ 0 := by
  obtain ⟨O, u, hO, hu, h1⟩ := G.exists_rat_char hg h
  obtain ⟨f, hf⟩ := exists_tuple_twice (O.map Function.Embedding.inr) (M := M)
    (by simpa using (Nat.mul_le_mul_left 2 ((card_le_univ O).trans
      (Fintype.card_fin _).le)).trans hM) (Sum.inl ⟨0, hr⟩ : G.S.Ix)
  have hcw : ∀ p, G.cw M (fun q : κ × Fin M => f q.2) p = 2 • ∑ l ∈ O, (G.S.A l : Fin G.S.r → ℤ) := fun p => by
    have := hf (fun a => Multiplicative.ofAdd (G.S.wt a)) rfl
    simp only [prod_map, Function.Embedding.inr_apply, ← ofAdd_sum, ← ofAdd_nsmul] at this
    exact congrArg Multiplicative.toAdd this
  refine ⟨fun q => f q.2, ?_, ?_⟩
  · rw [nu, Fintype.prod_prod_type, ← h1, ← e.prod_comp]
    refine prod_congr rfl fun p _ => ?_
    rw [hf (fun a => τ p (G.lamI a)) (by simp [lamI]), ← he, RingHom.comp_apply, hu, map_prod]
    simp [lamI, RFr.tor, lam, RSys.wt]
  · by_contra! h0
    obtain ⟨σ⟩ : Nonempty (k →+* ℂ) := inferInstance
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hO
    have := eq_zero_of_sum_forms (fun p => (τ p).comp (algebraMap k L))
      (fun p q h => e.injective (by simpa only [he] using h))
      (fun p => wform (G.bas (τ p)) (G.cw M (fun q : κ × Fin M => f q.2) p)) h0 (e.symm σ)
      ((G.bas (τ (e.symm σ))).v (.inl j))
    rw [wform_v, hcw] at this
    have h2 : (2 : ℤ) * (∑ l ∈ O, (G.S.A l : Fin G.S.r → ℤ)) j = 0 := by exact_mod_cast this
    exact hj (by simpa using h2)

/-- If the torus is isotropic, some rational vector of its Cartan subalgebra has more
distinct infinitesimal values than `g` has values. -/
theorem exists_more_nodes (hg : IsIntegral ℤ g) (hr : 0 < G.S.r) (hM : 2 * G.S.m ≤ M)
    (e : κ ≃ (k →+* ℂ)) (he : ∀ p, (τ p).comp (algebraMap k L) = e p) (h : ¬ G.Aniso) :
    ∃ y : Vec D k,
      (∀ p a b, wform (G.bas (τ p)) (G.S.wt a) (e p ∘ y) =
        wform (G.bas (τ p)) (G.S.wt b) (e p ∘ y) → G.S.cls a = G.S.cls b) ∧
      ∀ v : (κ × Fin M → G.S.Ix) → ℂ, (∀ f f', v f = v f' → G.Lam τ M f y = G.Lam τ M f' y) →
        (∀ f, v f = 1 → G.Lam τ M f y = 0) → (nodes (G.nu τ M)).card < (nodes v).card := by
  have hinj : Function.Injective fun p => (τ p).comp (algebraMap k L) :=
    fun p q h => e.injective (by simpa only [he] using h)
  let l : Option (κ × Fin M → G.S.Ix) ⊕ (κ × G.S.Ix) → Vec D k →+ ℂ
    | .inl none => 0
    | .inl (some f) => G.Lam τ M f
    | .inr (p, a) => AddMonoidHom.mk' (fun y => wform (G.bas (τ p)) (G.S.wt a) (e p ∘ y))
        fun x y => by rw [← map_add]; congr 1; ext i; simp
  obtain ⟨y, hy⟩ := exists_sep l
  have h0 : ∀ f, G.Lam τ M f y = 0 → G.nu τ M f = 1 := fun f hf =>
    G.nu_eq_one hinj (hy (.inl (some f)) (.inl none) hf)
  refine ⟨y, fun p a b hab => ?_, fun v hv hv1 => ?_⟩
  · have := hy (.inr (p, a)) (.inr (p, b)) hab
    refine G.S.cls_eq_of_wt (sub_eq_zero.1 (funext fun j => ?_))
    have := eq_zero_of_sum_forms (κ := Unit) (fun _ => e p) (fun _ _ _ => rfl)
      (fun _ => wform (G.bas (τ p)) (G.S.wt a - G.S.wt b)) (fun x => by
        have := this x
        change wform _ _ _ = wform _ _ _ at this
        simp only [Fintype.sum_unique]
        rw [← sub_eq_zero.2 this]
        simp [wform_apply, sub_mul, sum_sub_distrib]) () ((G.bas (τ p)).v (.inl j))
    rw [wform_v] at this
    exact_mod_cast this
  · obtain ⟨f, hf1, x, hx⟩ := G.exists_nu_eq_one hg hr hM e he h
    refine card_nodes_lt (i₀ := f) (fun f f' hff => ?_) (fun f hf => h0 f (hv1 f hf))
      (fun h => hx (hy (.inl (some f)) (.inl none) (hv1 f h) x)) hf1
    have := hy (.inl (some f)) (.inl (some f')) (hv f f' hff)
    have key : ∀ p, G.cw M f p = G.cw M f' p := fun p => sub_eq_zero.1 (funext fun j => by
      have := eq_zero_of_sum_forms _ hinj
        (fun p => wform (G.bas (τ p)) (G.cw M f p - G.cw M f' p)) (fun x => by
          have := this x
          change ∑ p, _ = ∑ p, _ at this
          rw [← sub_eq_zero.2 this, ← sum_sub_distrib]
          simp [wform_apply, sub_mul, sum_sub_distrib]) p ((G.bas (τ p)).v (.inl j))
      rw [wform_v] at this
      exact_mod_cast this)
    simp only [nu_eq, key]

end GTor

/-! ### Compact places -/

open scoped ComplexOrder in
theorem norm_le_one_of_unitary {D : ℕ} {b : (Mat D ℂ)ˣ} {M : Mat D ℂ}
    (hM : ((b : Mat D ℂ) * M * ((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) : Mat D ℂ) ∈
      Matrix.unitaryGroup (Fin D) ℂ) {v : Vec D ℂ} {l : ℂ} (hv : v ≠ 0) (hl : M *ᵥ v = l • v) :
    ‖l‖ ≤ 1 := by
  set U : Mat D ℂ := (b : Mat D ℂ) * M * ((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ)
  set w := (b : Mat D ℂ) *ᵥ v
  have hw : w ≠ 0 := fun h => hv (by
    have := congrArg (((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) *ᵥ ·) h
    simpa [w, mulVec_mulVec] using this)
  have hU : U *ᵥ w = l • w := by
    simp only [U, w, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← mulVec_mulVec, hl, mulVec_smul]
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hM
  have key : star w ⬝ᵥ w = (star l * l) * (star w ⬝ᵥ w) := by
    have : star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = star w ⬝ᵥ w := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hUU, one_mulVec]
    conv_lhs => rw [← this, hU, star_smul, smul_dotProduct, dotProduct_smul]
    simp [mul_assoc]
  have hne : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.1 h)
  have h1 : star l * l = 1 := mul_right_cancel₀ hne (by rw [← key, one_mul])
  have h2 := congrArg norm h1
  simp only [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg l]

namespace GTor
variable {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L]
  {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

/-- The torus point attached to a coweight. -/
def pow2 (w : Fin G.S.r → ℤ) : Fin G.S.r → Lˣ := fun j => Units.mk0 (2 : L) two_ne_zero ^ w j

theorem mono_pow2 (w a : Fin G.S.r → ℤ) :
    mono (G.pow2 w) a = Units.mk0 (2 : L) two_ne_zero ^ (a ⬝ᵥ w) := by
  have : ∀ s : Finset (Fin G.S.r), ∏ j ∈ s, G.pow2 w j ^ a j =
      Units.mk0 (2 : L) two_ne_zero ^ ∑ j ∈ s, a j * w j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, _root_.zpow_add, pow2,
        ← _root_.zpow_mul, mul_comm (w j)]
  exact this _

theorem rat'_pow2 {w : Fin G.S.r → ℤ} (hw : ∀ σ i, G.S.ev w (G.π σ i) = G.S.ev w i) :
    G.Rat' (G.pow2 w) := fun σ i => by
  change ((mono (G.pow2 w) (G.S.A _) : Lˣ) : L) = σ ((mono (G.pow2 w) (G.S.A _) : Lˣ) : L)
  rw [mono_pow2, mono_pow2, show G.S.A (G.π σ i) ⬝ᵥ w = G.S.A i ⬝ᵥ w from hw σ i]
  simp [map_ofNat]

theorem aniso_of_norm {τ : L →+* ℂ}
    (h : ∀ w, G.Rat' w → ∀ i, ‖τ ((mono w (G.S.A i) : Lˣ) : L)‖ = 1) : G.Aniso := by
  intro w hw
  ext j
  have := h _ (G.rat'_pow2 hw) (G.S.s j)
  rw [mono_pow2] at this
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_ofNat, norm_zpow,
    Complex.norm_ofNat] at this
  have h2 : G.S.A (G.S.s j) ⬝ᵥ w = w j := G.S.ev_s w j
  rw [h2] at this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 this

variable [FiniteDimensional k L] [IsGalois k L]

/-- At an embedding where automorphisms are unitary, torus points have modulus one. -/
theorem norm_eq_one_of_unitary {τ : L →+* ℂ} {b : (Mat D ℂ)ˣ}
    (hb : ∀ a : (Mat D k)ˣ, PreservesBracket c (a : Mat D k) →
      ((b : Mat D ℂ) * (a : Mat D k).map (τ.comp (algebraMap k L)) *
        ((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) : Mat D ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {w : Fin G.S.r → Lˣ} (hw : G.Rat' w) (i : Fin G.S.m) :
    ‖τ ((mono w (G.S.A i) : Lˣ) : L)‖ = 1 := by
  obtain ⟨a, ha⟩ := (G.exists_down_iff w).2 hw
  have hp : PreservesBracket c (a : Mat D k) := fun x y => comp_inj (algebraMap k L) (by
    have : PreservesBracket (c.map (algebraMap k L)) (G.R.T w : Mat D L) := G.R.T_mem G.ss w
    dsimp only
    rw [← map_mulVec', ha, ← br_map, this, ← br_map, ← map_mulVec', ← map_mulVec', ha])
  have hU := hb a hp
  have hle : ∀ i, ‖τ ((mono w (G.S.A i) : Lˣ) : L)‖ ≤ 1 := fun i =>
    norm_le_one_of_unitary hU (v := τ ∘ G.R.e i)
      (fun h => G.R.e_ne_zero i ((comp_eq_zero τ).1 h)) (by
        rw [← map_map rfl, ha, map_mulVec', RFr.T_e, comp_smul'])
  have h1 := hle i
  have h2 := hle (G.S.neg i)
  rw [G.S.A_neg, mono_neg, Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖τ ((mono w (G.S.A i) : Lˣ) : L)‖ :=
    norm_pos_iff.2 ((map_ne_zero τ).2 (Units.ne_zero _))
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end GTor

end

end LieArith
