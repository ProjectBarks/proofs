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

public import HomologyGrowth.ReductionTheory.Comb

@[expose] public section

/-!
# The uniform model in coordinates given by a basis
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix Module

noncomputable section

/-- A common denominator. -/
theorem exists_den {ι : Type} [Finite ι] (f : ι → ℚ) : ∃ N : ℤ, N ≠ 0 ∧ ∀ i, IsI (N * f i) := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, ((f i).den : ℤ), Finset.prod_ne_zero_iff.2 fun i _ => by simp, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => ((f i).den : ℤ)) (Finset.mem_univ i)
  refine ⟨k * (f i).num, ?_⟩
  rw [hk]; push_cast; rw [← Rat.den_mul_eq_num]; ring

/-- A common exponent for monotone conditions. -/
theorem exists_common_nat {ι : Type} [Finite ι] (P : ι → ℕ → Prop)
    (hmono : ∀ i k l, k ≤ l → P i k → P i l) (h : ∀ i, ∃ k, P i k) : ∃ k, ∀ i, P i k := by
  choose f hf using h
  obtain ⟨M, hM⟩ := Finite.exists_le f
  exact ⟨M, fun i => hmono i _ _ (hM i) (hf i)⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} {α κ : Type}

/-- Coordinates in the basis `b`. -/
def co (b : Basis (Fin n) ℚ V) : V ≃ₗ[ℚ] VQ n := b.equivFun

/-- `x` has integral coordinates in the basis `b`. -/
def InB (b : Basis (Fin n) ℚ V) (x : V) : Prop := co b x ∈ L0

/-- The matrix of an endomorphism. -/
def mat (b : Basis (Fin n) ℚ V) : Module.End ℚ V →* MQ n where
  toFun f := LinearMap.toMatrix' ((co b).toLinearMap ∘ₗ f ∘ₗ (co b).symm.toLinearMap)
  map_one' := ext_mulVec fun x => by
    rw [LinearMap.toMatrix'_mulVec, one_mulVec]; exact (co b).apply_symm_apply x
  map_mul' f g := ext_mulVec fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl

theorem mat_mulVec (b : Basis (Fin n) ℚ V) (f : Module.End ℚ V) (x : V) :
    mat b f *ᵥ co b x = co b (f x) := by
  change LinearMap.toMatrix' _ *ᵥ _ = _
  rw [LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem mat_ext (b : Basis (Fin n) ℚ V) {M N : MQ n}
    (h : ∀ x, M *ᵥ co b x = N *ᵥ co b x) : M = N :=
  ext_mulVec fun x => by obtain ⟨x, rfl⟩ := (co b).surjective x; exact h x

theorem mat_surj (b : Basis (Fin n) ℚ V) (M : MQ n) : ∃ f, mat b f = M :=
  ⟨(co b).symm.toLinearMap ∘ₗ toLin' M ∘ₗ (co b).toLinearMap, mat_ext b fun x => by
    rw [mat_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl⟩

theorem mat_inj (b : Basis (Fin n) ℚ V) : Function.Injective (mat b) := fun f g h =>
  LinearMap.ext fun x => (co b).injective (by rw [← mat_mulVec, ← mat_mulVec, h])

theorem mat_comm (b : Basis (Fin n) ℚ V) (f g : Module.End ℚ V) :
    mat b f * mat b g = mat b g * mat b f ↔ f * g = g * f := by
  rw [← map_mul, ← map_mul]; exact (mat_inj b).eq_iff


/-- The Gram matrix. -/
def gram (b : Basis (Fin n) ℚ V) (β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) : MQ n := Matrix.of fun i j => β (b i) (b j)

theorem bil_gram (b : Basis (Fin n) ℚ V) (β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (x y : V) :
    bil (gram b β) (co b x) (co b y) = β x y := by
  conv_rhs => rw [← (show ∑ i, co b x i • b i = x from b.sum_equivFun x),
    ← (show ∑ i, co b y i • b i = y from b.sum_equivFun y)]
  simp only [bil, gram, dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gram_ext (b : Basis (Fin n) ℚ V) {M N : MQ n}
    (h : ∀ x y, bil M (co b x) (co b y) = bil N (co b x) (co b y)) :
    M = N :=
  ext_bil fun x y => by
    obtain ⟨x, rfl⟩ := (co b).surjective x; obtain ⟨y, rfl⟩ := (co b).surjective y; exact h x y

/-- The data of the uniform model on an abstract space. -/
structure Abs (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) (α κ : Type) where
  b : Basis (Fin n) ℚ V
  β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  symm : ∀ x y, β x y = β y x
  c : α → Module.End ℚ V
  s : Module.End ℚ V
  t : Module.End ℚ V
  st : s * t = 1
  sint : ∀ x, InB b x → InB b (s x)
  sadj : ∀ x y, β (s x) y = β x (s y)
  scomm : ∀ j, s * c j = c j * s
  w : κ → V
  aniso : ∀ x, x ≠ 0 → ∃ j, β x (c j x) ≠ 0

namespace Abs
variable (Q : Abs V n α κ)

/-- The conditions defining the group. -/
structure Ok (f : Module.End ℚ V) : Prop where
  isom : ∀ x y, Q.β (f x) (f y) = Q.β x y
  comm : ∀ j, f * Q.c j = Q.c j * f
  scomm : f * Q.s = Q.s * f
  fix : ∀ l, f (Q.w l) = Q.w l
  den : ∃ k, ∀ x, InB Q.b x → InB Q.b ((Q.s ^ k) (f x))

variable [Finite α] [Finite κ]

/-- A group acting faithfully on `V` whose image is cut out by `Q.Ok` carries a combing. -/
theorem combed {Γ : Type} [Group Γ] (ρ : Γ →* Module.End ℚ V) (hinj : Function.Injective ρ)
    (hρ : ∀ γ, Q.Ok (ρ γ))
    (hsurj : ∀ f f' : Module.End ℚ V, f * f' = 1 → f' * f = 1 → Q.Ok f → Q.Ok f' →
      ∃ γ, ρ γ = f) : Combed Γ := by
  set b := Q.b
  -- common denominator
  obtain ⟨N, hN, hden⟩ := exists_den (ι := (Fin n × Fin n) ⊕ (α × Fin n × Fin n) ⊕ (κ × Fin n))
    (Sum.elim (fun p => gram b Q.β p.1 p.2) (Sum.elim (fun p => mat b (Q.c p.1) p.2.1 p.2.2)
      fun p => co b (Q.w p.1) p.2))
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  let J : MQ n := gram b ((N : ℚ) • Q.β)
  have hJ : ∀ x y, bil J (co b x) (co b y) = N * Q.β x y := fun x y =>
    bil_gram b _ x y
  have hJint : ∀ i j, IsI (J i j) := fun i j => hden (.inl (i, j))
  have hJsymm : Jᵀ = J := Matrix.ext fun i j => by
    change (N : ℚ) * Q.β (b j) (b i) = N * Q.β (b i) (b j); rw [Q.symm]
  have hdet : J.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨x, rfl⟩ := (co b).surjective v
    obtain ⟨j, hj⟩ := Q.aniso x fun e => hv (by simp [e])
    have := hJ (Q.c j x) x
    rw [bil, hv0, dotProduct_zero, Q.symm] at this
    exact hj ((mul_eq_zero.1 this.symm).resolve_left hN')
  let Jg : GQ n := ofDet J hdet
  let S : GQ n := mkG (mat b Q.s) (mat b Q.t) (by rw [← map_mul, Q.st, map_one])
  let c' : Option α → MQ n := fun o => o.elim (mat b Q.s) fun j => (N : ℚ) • mat b (Q.c j)
  have hc' : ∀ j x, c' (some j) *ᵥ co b x = co b ((N : ℚ) • Q.c j x) := fun j x => by
    change ((N : ℚ) • mat b (Q.c j)) *ᵥ _ = _
    rw [smul_mulVec, mat_mulVec, map_smul]
  have hsm : ∀ (M M' : MQ n), M * ((N : ℚ) • M') = ((N : ℚ) • M') * M ↔ M * M' = M' * M :=
    fun M M' => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact smul_right_inj hN'
  let ea := Finite.equivFin (Option α)
  let ek := Finite.equivFin κ
  obtain ⟨m, hm⟩ := isI_det hJint
  let D : Dat n (Nat.card (Option α)) (Nat.card κ) :=
    { J := Jg
      symm := hJsymm
      Jint := fun x hx y hy => isI_dot hy (maps_of_isI hJint hx)
      c := fun j => c' (ea.symm j)
      cint := fun j x hx => by
        rcases ea.symm j with _ | j
        · obtain ⟨x, rfl⟩ := (co b).surjective x
          change mat b Q.s *ᵥ _ ∈ _
          rw [mat_mulVec]; exact Q.sint x hx
        · exact maps_of_isI (M := (N : ℚ) • mat b (Q.c j))
            (fun i i' => hden (.inr (.inl (j, i, i')))) hx

      s := S
      sint := fun x hx => by
        have hx' : gi S *ᵥ x ∈ L0 := hx
        obtain ⟨y, hy⟩ := (co b).surjective (gi S *ᵥ x)
        rw [← gm_gi_v S x, ← hy]
        change mat b Q.s *ᵥ _ ∈ _
        rw [mat_mulVec]; exact Q.sint y (by rw [InB, hy]; exact hx')
      sadj := gram_ext b fun x y => by
        have e := bil_mul' J (mat b Q.s) 1 (co b x) (co b y)
        rw [mul_one, one_mulVec] at e
        change bil ((mat b Q.s)ᵀ * J) _ _ = bil (J * mat b Q.s) _ _
        rw [e, mat_mulVec, hJ, Q.sadj, ← hJ, ← mat_mulVec, bil, bil, mulVec_mulVec]
      scomm := fun j => by
        rcases ea.symm j with _ | j
        · rfl
        · exact (hsm _ _).2 ((mat_comm b _ _).2 (Q.scomm j))
      smem := ⟨ea none, by rw [ea.symm_apply_apply]; rfl⟩
      w := fun l => (N : ℚ) • co b (Q.w (ek.symm l))
      wint := fun l i => hden (.inr (.inr (ek.symm l, i)))
      aniso := fun v hv => by
        obtain ⟨x, rfl⟩ := (co b).surjective v
        obtain ⟨j, hj⟩ := Q.aniso x fun e => hv (by simp [e])
        refine ⟨ea (some j), ?_⟩
        rw [ea.symm_apply_apply, hc']
        change bil J _ _ ≠ 0
        rw [hJ, map_smul, smul_eq_mul]
        exact mul_ne_zero hN' (mul_ne_zero hN' hj)
      m := m
      m0 := fun e => hdet (by rw [← hm, e]; simp)
      idx := fun x hx => by
        have h1 : J *ᵥ x ∈ L0 := fun i => by
          have := hx _ (single_mem i)
          change IsI (bil J _ _) at this
          simpa [bil] using this
        have h2 : (J.det • gi Jg) *ᵥ J *ᵥ x ∈ L0 :=
          maps_of_isI (fun i j => isI_adj hJint (gm_gi Jg) i j) h1
        rw [smul_mulVec, show gi Jg *ᵥ J *ᵥ x = x from gi_gm_v Jg x, ← hm,
          Int.cast_smul_eq_zsmul] at h2
        exact h2 }
  have hsh : ∀ k x, D.sh k (co b x) = co b ((Q.s ^ k) x) := fun k x => by
    rw [Dat.sh, Dat.gm_pow, ← mat_mulVec, map_pow]; rfl
  have hok : ∀ f, D.Ok (mat b f) ↔ Q.Ok f := fun f => by
    constructor
    · intro h
      refine ⟨fun x y => ?_, fun j => ?_, (mat_comm b _ _).1 h.scomm, fun l => ?_, ?_⟩
      · have := h.pres (co b x) (co b y)
        change bil J _ _ = bil J _ _ at this
        rw [mat_mulVec, mat_mulVec, hJ, hJ] at this
        exact mul_left_cancel₀ hN' this
      · have := h.comm (ea (some j))
        change _ * c' (ea.symm _) = c' (ea.symm _) * _ at this
        rw [ea.symm_apply_apply] at this
        exact (mat_comm b _ _).1 ((hsm _ _).1 this)
      · have := h.fix (ek l)
        change _ *ᵥ ((N : ℚ) • co b (Q.w (ek.symm _))) =
          (N : ℚ) • co b (Q.w (ek.symm _)) at this
        rw [ek.symm_apply_apply, mulVec_smul, mat_mulVec] at this
        exact (co b).injective (smul_right_injective _ hN' this)
      · obtain ⟨k, hk⟩ := h.den
        exact ⟨k, fun x hx => by
          have := hk _ hx; rwa [mat_mulVec, hsh] at this⟩
    · intro h
      refine ⟨gram_ext b fun x y => ?_, fun j => ?_, (mat_comm b _ _).2 h.scomm, fun l => ?_, ?_⟩
      · rw [bil_mul', mat_mulVec, mat_mulVec]
        change bil J _ _ = bil J _ _
        rw [hJ, hJ, h.isom]
      · change _ * c' (ea.symm _) = c' (ea.symm _) * _
        rcases ea.symm j with _ | j
        · exact (mat_comm b _ _).2 h.scomm
        · exact (hsm _ _).2 ((mat_comm b _ _).2 (h.comm j))
      · change _ *ᵥ ((N : ℚ) • co b (Q.w (ek.symm _))) = (N : ℚ) • _
        rw [mulVec_smul, mat_mulVec, h.fix]
      · obtain ⟨k, hk⟩ := h.den
        refine ⟨k, fun v hv => ?_⟩
        obtain ⟨x, rfl⟩ := (co b).surjective v
        rw [mat_mulVec, hsh]; exact hk x hv
  let ρ' : Γ →* GQ n := Units.map (mat b) |>.comp ρ.toHomUnits
  let i : Γ →* D.Δ := ρ'.codRestrict D.Δ fun γ => ⟨(hok _).2 (hρ γ), (hok _).2 (hρ γ⁻¹)⟩
  have hi : Function.Injective i := fun γ γ' e =>
    hinj (mat_inj b (congrArg (fun g : D.Δ => gm g.1) e))
  have hs : Function.Surjective i := fun g => by
    obtain ⟨f, hf⟩ := mat_surj b (gm g.1)
    obtain ⟨f', hf'⟩ := mat_surj b (gi g.1)
    obtain ⟨γ, rfl⟩ := hsurj f f'
      (mat_inj b (by rw [map_mul, hf, hf', map_one, gm_gi]))
      (mat_inj b (by rw [map_mul, hf, hf', map_one, gi_gm]))
      ((hok f).1 (hf ▸ Dat.ok g)) ((hok f').1 (hf' ▸ Dat.oki g))
    exact ⟨γ, Subtype.ext (Units.ext hf)⟩
  have : i.range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.2 hs]; infer_instance
  exact D.combed.of_finiteIndex i hi

end Abs

end

end ReductionTheory
