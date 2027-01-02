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

public import HomologyGrowth.FormTheory.BaseForm
public import HomologyGrowth.ReductionTheory.Inst
public import HomologyGrowth.Shared.Dual

@[expose] public section

/-!
# The rational model `IDat` of an abstract space with a form and an algebra of operators
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FormTheory

open Matrix ReductionTheory Shared Module NumberField

noncomputable section

/-- A rational symmetric form with an algebra `ι → E` of operators stable under the adjoint. -/
structure QMod (V E ι : Type) [AddCommGroup V] [Module ℚ V] [Field E] [NumberField E]
    [Fintype ι] [DecidableEq ι] where
  β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  symm : ∀ x y, β x y = β y x
  nd : ∀ x, (∀ y, β x y = 0) → x = 0
  ρ : (ι → E) →ₐ[ℚ] Module.End ℚ V
  τ : E ≃ₐ[ℚ] E
  ττ : ∀ e, τ (τ e) = e
  adj : ∀ a x y, β (ρ a x) y = β x (ρ (fun i ↦ τ (a i)) y)

/-- `mat` as an algebra homomorphism. -/
def matA {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (b : Basis (Fin n) ℚ V) :
    Module.End ℚ V →ₐ[ℚ] MQ n :=
  AlgHom.ofLinearMap (AddMonoidHom.mk' (mat b) fun f g ↦ mat_ext b fun x ↦ by
      rw [add_mulVec, mat_mulVec, mat_mulVec, mat_mulVec, LinearMap.add_apply,
        map_add]).toRatLinearMap (map_one (mat b)) (map_mul (mat b))

/-- A lattice in coordinates. -/
def latQ {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (b : Basis (Fin n) ℚ V)
    (L : Submodule ℤ V) : Lat n :=
  L.comap ((co b).symm.toLinearMap.restrictScalars ℤ)

theorem mem_latQ {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (b : Basis (Fin n) ℚ V)
    (L : Submodule ℤ V) (x : V) : co b x ∈ latQ b L ↔ x ∈ L := by
  change (co b).symm (co b x) ∈ L ↔ _; rw [LinearEquiv.symm_apply_apply]

theorem exists_basis_latQ {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (b : Basis (Fin n) ℚ V) (L₀ L : Submodule ℤ V) [L₀.IsFullLattice ℚ] [L.IsFullLattice ℚ]
    (hb : ∀ x, InB b x ↔ x ∈ L₀) : ∃ P : GQ n, im P L0 = latQ b L := by
  have : FiniteDimensional ℚ V := Module.Finite.of_basis b
  obtain ⟨k, hk, h1⟩ := exists_nsmul_full L (Submodule.IsLattice.fg ℚ L₀)
  obtain ⟨l, hl, h2⟩ := exists_nsmul_full L₀ (Submodule.IsLattice.fg ℚ L)
  have sc : ∀ q : ℚ, q ≠ 0 → ∃ g : GQ n, ∀ x, gm g *ᵥ x = q • x := fun q hq ↦
    ⟨mkG (q • 1) (q⁻¹ • 1) (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hq, one_smul, one_mul]),
      fun x ↦ by change (q • (1 : MQ n)) *ᵥ x = _; rw [smul_mulVec, one_mulVec]⟩
  obtain ⟨g, hg⟩ := sc k (by exact_mod_cast hk)
  obtain ⟨g', hg'⟩ := sc l (by exact_mod_cast hl)
  refine exists_basis g g'⁻¹ (fun v hv ↦ ?_) fun v hv ↦ ?_
  · obtain ⟨x, hx⟩ := (co b).surjective (gi g *ᵥ v)
    rw [← gm_gi_v g v, ← hx, hg, ← map_smul, mem_latQ, Nat.cast_smul_eq_nsmul]
    exact h1 x ((hb x).1 (by rw [InB, hx]; exact hv))
  · obtain ⟨x, rfl⟩ := (co b).surjective v
    rw [mem_im, gi_inv, hg', ← map_smul, Nat.cast_smul_eq_nsmul]
    exact (hb _).2 (h2 x ((mem_latQ b L x).1 hv))

namespace QMod

variable {V E ι : Type} [AddCommGroup V] [Module ℚ V] [Field E] [NumberField E]
  [Fintype ι] [DecidableEq ι] (Q : QMod V E ι)

/-- The generating operators. -/
def gen (s : ℕ) (j : ι × Free.ChooseBasisIndex ℤ (𝓞 E)) : Module.End ℚ V :=
  Q.ρ ((s : ℚ) • Pi.single j.1 (integralBasis E j.2))

/-- Isometries commuting with the operators. -/
def Ok (f : Module.End ℚ V) : Prop :=
  (∀ x y, Q.β (f x) (f y) = Q.β x y) ∧ ∀ a, f * Q.ρ a = Q.ρ a * f

/-- Lattices controlled by the constants `t`, `s`, `m`. -/
structure Good (t s m : ℕ) (L : Submodule ℤ V) : Prop where
  int : ∀ x ∈ L, ∀ y ∈ L, IsI (t * Q.β x y)
  idx : ∀ x, (∀ y ∈ L, IsI (t * Q.β y x)) → m • x ∈ L
  stab : ∀ (i : ι) (w : 𝓞 E), ∀ x ∈ L, (s : ℚ) • Q.ρ (Pi.single i (w : E)) x ∈ L

theorem gen_apply (s : ℕ) (j : ι × Free.ChooseBasisIndex ℤ (𝓞 E)) (x : V) :
    Q.gen s j x = (s : ℚ) • Q.ρ (Pi.single j.1 (RingOfIntegers.basis E j.2 : E)) x := by
  rw [gen, map_smul, integralBasis_apply]; rfl

theorem mem_span_gen {s : ℕ} (hs : s ≠ 0) (a : ι → E) :
    Q.ρ a ∈ Submodule.span ℚ (Set.range (Q.gen s)) := by
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  rw [← Finset.univ_sum_single a, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [← (integralBasis E).sum_repr (a i)]
  change ((Q.ρ.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ : ι ↦ E) i) _) ∈ _
  rw [map_sum]
  refine sum_mem fun k _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ hs').1 ?_)
  change (s : ℚ) • Q.ρ (Pi.single i _) ∈ _
  rw [← map_smul Q.ρ]
  exact Submodule.subset_span ⟨(i, k), rfl⟩

/-- Construction of the model. -/
theorem exists_model (hP : PushC) (hC : CobC) {Γ : Type} [Group Γ]
    (act : Γ →* Module.End ℚ V) (hinj : Function.Injective act) (hact : ∀ g, Q.Ok (act g))
    (hsurj : ∀ f f' : Module.End ℚ V, f * f' = 1 → f' * f = 1 → Q.Ok f → Q.Ok f' →
      ∃ g, act g = f)
    {t s m : ℕ} (ht : t ≠ 0) (hs : s ≠ 0) (hm : m ≠ 0)
    (L₀ : Submodule ℤ V) [L₀.IsFullLattice ℚ] (h₀ : Q.Good t s m L₀) :
    ∃ Δ : Subgroup Γ, (∀ g, g ∈ Δ ↔ ∀ x, act g x ∈ L₀ ↔ x ∈ L₀) ∧
      (∃ (Δ' : Type) (_ : Group Δ'), Nonempty (Δ' ≃* Δ) ∧ BarFilt Δ') ∧
      ∃ R : Finset (Submodule ℤ V), ∀ L : Submodule ℤ V, L.IsFullLattice ℚ → Q.Good t s m L →
        ∃ g, ∃ L' ∈ R, ∀ x, act g x ∈ L ↔ x ∈ L' := by
  classical
  obtain ⟨n, b, hb⟩ := exists_basis_int (Submodule.IsLattice.fg ℚ L₀)
    (Submodule.IsFullLattice.span_eq_top (A := ℚ))
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  let J : MQ n := ReductionTheory.gram b ((t : ℚ) • Q.β)
  have hJ : ∀ x y, bil J (co b x) (co b y) = t * Q.β x y := fun x y ↦ bil_gram b _ x y
  have hJs : Jᵀ = J := Matrix.ext fun i j ↦ by
    change (t : ℚ) * Q.β (b j) (b i) = t * Q.β (b i) (b j); rw [Q.symm]
  have hdet : J.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨x, rfl⟩ := (co b).surjective v
    refine hv ?_
    rw [Q.nd x fun y ↦ ?_, map_zero]
    have := hJ y x
    rw [bil, hv0, dotProduct_zero, Q.symm] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ht'
  let Jg : GQ n := ofDet J hdet
  let ρ := (matA b).comp Q.ρ
  have hρ : ∀ a, ρ a = mat b (Q.ρ a) := fun _ ↦ rfl
  have hadj : ∀ a, J * ρ a = (ρ fun i ↦ Q.τ (a i))ᵀ * J := fun a ↦ gram_ext b fun x y ↦ by
    have e := bil_mul' J (mat b (Q.ρ fun i ↦ Q.τ (a i))) 1 (co b x) (co b y)
    rw [mul_one, one_mulVec] at e
    rw [hρ, hρ, e, mat_mulVec, hJ, Q.adj, show (fun i ↦ Q.τ (Q.τ (a i))) = a from
      funext fun i ↦ Q.ττ _, bil, ← mulVec_mulVec, mat_mulVec, ← bil, hJ]
  have hadj' : ∀ a, gi Jg * (ρ a)ᵀ * J = ρ fun i ↦ Q.τ (a i) := fun a ↦ by
    have := hadj fun i ↦ Q.τ (a i)
    simp only [Q.ττ] at this
    rw [mul_assoc, ← this, ← mul_assoc, show gi Jg * J = 1 from gi_gm Jg, one_mul]
  let ea := Finite.equivFin (ι × Free.ChooseBasisIndex ℤ (𝓞 E))
  let c := fun j ↦ mat b (Q.gen s (ea.symm j))
  have hspan : ∀ a, ρ a ∈ Submodule.span ℚ (Set.range c) := fun a ↦ by
    have := Submodule.mem_map_of_mem (f := (matA b).toLinearMap) (Q.mem_span_gen hs a)
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨ea j, by simp [c]; rfl⟩
  obtain ⟨G0, G0i, h1, h2, h3, h4, h5⟩ := exists_base_form ρ c J Q.τ Q.ττ hadj
    (fun j ↦ ⟨_, rfl⟩) hspan
  have hL0 : latQ b L₀ = L0 := by
    ext v; obtain ⟨x, rfl⟩ := (co b).surjective v; rw [mem_latQ]; exact (hb x).symm
  have gint : ∀ L, Q.Good t s m L → latQ b L ≤ dual J (latQ b L) := fun L hL v hv w hw ↦ by
    obtain ⟨x, rfl⟩ := (co b).surjective v; obtain ⟨y, rfl⟩ := (co b).surjective w
    rw [hJ]; exact hL.int y ((mem_latQ _ _ _).1 hw) x ((mem_latQ _ _ _).1 hv)
  have gidx : ∀ L, Q.Good t s m L → ∀ v ∈ dual J (latQ b L), (m : ℤ) • v ∈ latQ b L :=
    fun L hL v hv ↦ by
      obtain ⟨x, rfl⟩ := (co b).surjective v
      rw [natCast_zsmul, ← map_nsmul, mem_latQ]
      exact hL.idx x fun y hy ↦ hJ y x ▸ hv _ ((mem_latQ _ _ _).2 hy)
  have gstab : ∀ L, Q.Good t s m L → ∀ j, ∀ v ∈ latQ b L, c j *ᵥ v ∈ latQ b L :=
    fun L hL j v hv ↦ by
      obtain ⟨x, rfl⟩ := (co b).surjective v
      rw [mat_mulVec, mem_latQ, gen_apply]
      exact hL.stab _ _ x ((mem_latQ _ _ _).1 hv)
  let D : IDat n _ :=
    { J := Jg, symm := hJs, Jint := hL0 ▸ gint L₀ h₀, c := c, cint := hL0 ▸ gstab L₀ h₀
      m := m, m0 := by exact_mod_cast hm, idx := hL0 ▸ gidx L₀ h₀
      comm := fun i j ↦ (mat_comm b _ _).2 (by rw [gen, gen, ← map_mul, ← map_mul, mul_comm])
      one_mem := map_one ρ ▸ hspan 1
      mul_mem := fun i j ↦ by
        change ρ _ * ρ _ ∈ _; rw [← map_mul]; exact hspan _
      adj_mem := fun j ↦ (hadj' _).symm ▸ hspan _
      G0 := G0, G0i := G0i, G0_mul := h1, G0_symm := h2, G0_pos := h3, G0_adj := h4
      G0_dual := h5 }
  have hok : ∀ f, D.Ok (mat b f) ↔ Q.Ok f := fun f ↦ by
    constructor
    · rintro ⟨o1, o2⟩
      refine ⟨fun x y ↦ ?_, fun a ↦ span_comm ?_ (Q.mem_span_gen hs a)⟩
      · have := congrArg (fun M ↦ bil M (co b x) (co b y)) o1
        change bil (_ * J * _) _ _ = bil J _ _ at this
        rw [bil_mul', mat_mulVec, mat_mulVec, hJ, hJ] at this
        exact mul_left_cancel₀ ht' this
      · rintro _ ⟨j, rfl⟩
        have := o2 (ea j)
        change _ * mat b (Q.gen s (ea.symm _)) = mat b (Q.gen s (ea.symm _)) * _ at this
        rw [ea.symm_apply_apply] at this
        exact (mat_comm b _ _).1 this
    · rintro ⟨o1, o2⟩
      refine ⟨gram_ext b fun x y ↦ ?_, fun j ↦ (mat_comm b _ _).2 (o2 _)⟩
      change bil (_ * J * _) _ _ = bil J _ _
      rw [bil_mul', mat_mulVec, mat_mulVec, hJ, hJ, o1]
  let ψ : Γ →* GQ n := (Units.map (mat b)).comp act.toHomUnits
  have hψ : ∀ g x, gm (ψ g) *ᵥ co b x = co b (act g x) := fun g x ↦ mat_mulVec b _ x
  have him : ∀ g L L', im (ψ g) (latQ b L') = latQ b L → ∀ x, act g x ∈ L ↔ x ∈ L' :=
    fun g L L' h x ↦ by rw [← mem_latQ b, ← h, ← hψ, mv_mem_im, mem_latQ]
  have hU : ∀ g, ψ g ∈ D.U := fun g ↦ ⟨(hok _).2 (hact g), (hok _).2 (hact g⁻¹)⟩
  have hUs : ∀ u ∈ D.U, ∃ g, ψ g = u := fun u hu ↦ by
    obtain ⟨f, hf⟩ := mat_surj b (gm u)
    obtain ⟨f', hf'⟩ := mat_surj b (gi u)
    obtain ⟨g, rfl⟩ := hsurj f f'
      (mat_inj b (by rw [map_mul, hf, hf', map_one, gm_gi]))
      (mat_inj b (by rw [map_mul, hf, hf', map_one, gi_gm]))
      ((hok f).1 (hf ▸ hu.1)) ((hok f').1 (hf' ▸ hu.2))
    exact ⟨g, Units.ext hf⟩
  obtain ⟨push⟩ := hP _ _ D
  obtain ⟨hbar, R, hR⟩ := hC _ _ D push
  let Δ := D.Γ.comap ψ
  let i : Δ →* D.Γ := ψ.subgroupComap D.Γ
  have hi : Function.Bijective i := ⟨fun g g' h ↦ Subtype.ext (hinj (mat_inj b
    (congrArg (fun u : D.Γ ↦ gm u.1) h))), fun u ↦ by
      obtain ⟨g, hg⟩ := hUs u.1 u.2.1
      exact ⟨⟨g, show ψ g ∈ D.Γ from hg ▸ u.2⟩, Subtype.ext hg⟩⟩
  refine ⟨Δ, fun g ↦ ⟨fun h ↦ him g L₀ L₀ (by rw [hL0]; exact h.2), fun h ↦ ⟨hU g, ?_⟩⟩,
    ⟨D.Γ, inferInstance, ⟨(MulEquiv.ofBijective i hi).symm⟩, hbar⟩, R.image fun M ↦ Classical.epsilon fun L ↦ latQ b L = M, fun L hfull hL ↦ ?_⟩
  · rw [← hL0]; ext v
    obtain ⟨x, hx⟩ := (co b).surjective (gi (ψ g) *ᵥ v)
    rw [← gm_gi_v (ψ g) v, ← hx, mv_mem_im, hψ, mem_latQ, mem_latQ, h]
  · obtain ⟨u, hu, M, hM, hML⟩ := hR (latQ b L)
      ⟨exists_basis_latQ b L₀ L hb, gint L hL, gidx L hL, gstab L hL⟩
    obtain ⟨g, rfl⟩ := hUs u hu
    have hex : ∃ L', latQ b L' = M := ⟨M.comap ((co b).toLinearMap.restrictScalars ℤ), by
      ext v; obtain ⟨x, rfl⟩ := (co b).surjective v; rw [mem_latQ]; rfl⟩
    exact ⟨g, _, Finset.mem_image_of_mem _ hM, him g L _ (by rw [Classical.epsilon_spec hex, hML])⟩

end QMod

end

end FormTheory
