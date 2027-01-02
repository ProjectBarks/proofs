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

public import SuperApproximation.Escape.Casimir
public import SuperApproximation.Escape.Place

/-!
# Escape for cocycles with values in an irreducible rational representation

Let `τ` be a nontrivial irreducible representation of `G` on `ℚ^m` with polynomial
coefficients. At a place `K` where `τ` is unbounded, choose an irreducible summand `N` of
`K^m` on which `τ` is unbounded. The space of polynomial cocycles with values in `N`
satisfies the hypotheses of Furstenberg's lemma, and every nonzero rational cocycle with
values in `ℚ^m` has nonzero projection to it.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Module Finset Expansion
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Generalities -/

section Gen
variable {G K V W : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- `κ` is a cocycle for `τ`. -/
def IsCoc (τ : G →* Module.End K V) (κ : G → V) : Prop := ∀ g h, κ (g * h) = κ g + τ g (κ h)

theorem IsCoc.one {τ : G →* Module.End K V} {κ : G → V} (h : IsCoc τ κ) : κ 1 = 0 := by
  have := h 1 1
  rw [mul_one, rep_one_apply] at this
  exact left_eq_add.1 this

theorem IsCoc.eq_zero {Ω : Finset G} (hΩ : GenSet Ω) {τ : G →* Module.End K V} {κ : G → V}
    (h : IsCoc τ κ) (h0 : ∀ g ∈ Ω, κ g = 0) : κ = 0 := funext <|
  hΩ.induction (P := fun g => κ g = 0) h.one
  fun g hg k ih => by rw [h, h0 g hg, ih, map_zero, add_zero]

/-- The restriction of a representation to an invariant subspace. -/
def subRep (τ : G →* Module.End K V) (U : Submodule K V) (hU : Inv τ U) :
    G →* Module.End K U where
  toFun g := (τ g).restrict (hU g)
  map_one' := by ext x; exact rep_one_apply τ x
  map_mul' g h := by ext x; exact rep_mul_apply τ g h x

theorem subRep_apply (τ : G →* Module.End K V) (U : Submodule K V) (hU : Inv τ U) (g : G)
    (x : U) : (subRep τ U hU g x : V) = τ g x := rfl

/-- Transport of a representation along a linear equivalence. -/
def conjRep (τ : G →* Module.End K V) (E : V ≃ₗ[K] W) : G →* Module.End K W where
  toFun g := E.toLinearMap ∘ₗ τ g ∘ₗ E.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

theorem conjRep_apply (τ : G →* Module.End K V) (E : V ≃ₗ[K] W) (g : G) (x : W) :
    conjRep τ E g x = E (τ g (E.symm x)) := rfl

variable [CharZero K] {R : Rigid G}

theorem pf_smul {f : G → K} (hf : f ∈ R.polK K) (v : V) : R.PF K fun g => f g • v :=
  fun l => by
    have : (fun g => l (f g • v)) = l v • f := by funext g; simp [mul_comm]
    rw [this]; exact Subalgebra.smul_mem _ hf _

theorem pf_sum {ι : Type*} (s : Finset ι) {F : ι → G → V} (h : ∀ i, R.PF K (F i)) :
    R.PF K fun g => ∑ i ∈ s, F i g := fun l => by
  have : (fun g => l (∑ i ∈ s, F i g)) = ∑ i ∈ s, fun g => l (F i g) := by
    funext g; simp
  rw [this]; exact Subalgebra.sum_mem _ fun i _ => h i l

theorem pf_of_comp {F : G → V} {L : V →ₗ[K] W} (hL : Function.Injective L)
    (h : R.PF K fun g => L (F g)) : R.PF K F := by
  obtain ⟨L', hL'⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  exact (h.map L').congr fun g => LinearMap.congr_fun hL' _

theorem pf_pi {m : ℕ} {F : G → Fin m → K} (h : ∀ i, (fun g => F g i) ∈ R.polK K) :
    R.PF K F := (pf_sum univ fun i => pf_smul (h i) (Pi.single i (1 : K))).congr fun g => by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

end Gen

/-! ### Escape on an abstract module -/

/-- Furstenberg's hypotheses on an abstract module, with unboundedness seen through a
linear map to a normed space. -/
theorem escapes_abstract {G K X Y : Type*} [Group G] [NontriviallyNormedField K]
    [ProperSpace K] [CharZero K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] {Ω : Finset G} (hΩ : GenSet Ω) {R : Rigid G}
    {ρ : G →* Module.End K X} (hρ : R.PRep ρ) {N : Submodule K X} (hinv : Inv ρ N)
    (htriv : ∀ g x, ρ g x - x ∈ N) (hmin : ∀ P, P ≠ ⊥ → Inv ρ P → N ≤ P)
    {x : X} (hx : x ∈ N) (L : X →ₗ[K] Y) (hunb : ∀ C : ℝ, ∃ g, C < ‖L (ρ g x)‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : X, v ≠ 0 → Escapes Ω c fun g => ∃ b : K, ρ g v = b • w := by
  let E : X ≃ₗ[K] (Fin (finrank K X) → K) := (Module.finBasis K X).equivFun
  let ρ' := conjRep ρ E
  have hρ' : R.PRep ρ' := fun v => (hρ (E.symm v)).map E.toLinearMap
  have hx0 : x ≠ 0 := by
    rintro rfl; obtain ⟨g, hg⟩ := hunb 0; simp at hg
  let N' := N.map E.toLinearMap
  have hmem : ∀ y, y ∈ N' ↔ E.symm y ∈ N := fun y => Submodule.mem_map_equiv N
  have hinv' : Inv ρ' N' := fun g y hy => (hmem _).2 (by
    rw [conjRep_apply, E.symm_apply_apply]; exact hinv g _ ((hmem _).1 hy))
  let L' := LinearMap.toContinuousLinearMap (L ∘ₗ E.symm.toLinearMap)
  have F : FurstHyp ρ' N' :=
    { ne_bot := fun h => hx0 (by
        have : E x ∈ N' := ⟨x, hx, rfl⟩
        rw [h, Submodule.mem_bot] at this; simpa using this)
      inv := hinv'
      triv := fun g y => (hmem _).2 (by simpa [ρ', conjRep_apply] using htriv g (E.symm y))
      orbit := fun P hP hf => by
        have hi := hρ'.inv_of_finite hf
        refine ⟨?_, hi⟩
        have : N ≤ P.comap E.toLinearMap := hmin _ (fun h => hP (by
            rw [eq_bot_iff]; intro y hy
            have : E.symm y ∈ P.comap E.toLinearMap := by simpa using hy
            rw [h, Submodule.mem_bot] at this; simpa using this)) fun g y hy => by
          have := hi g _ hy
          simpa [ρ', conjRep_apply] using this
        rintro _ ⟨y, hy, rfl⟩; exact this hy
      unb := fun C => by
        obtain ⟨g, hg⟩ := hunb (‖L'‖ * (C * ‖E x‖))
        refine ⟨g, E x, ⟨x, hx, rfl⟩, ?_⟩
        by_contra hle
        have := (L'.le_opNorm (ρ' g (E x))).trans
          (mul_le_mul_of_nonneg_left (not_lt.1 hle) (norm_nonneg _))
        simp [L', ρ', conjRep_apply] at this
        linarith
      det := hρ'.detOn_eq_one hinv' }
  obtain ⟨c, hc, H⟩ := F.escapes hΩ.nonempty hΩ.symm hΩ.gen
  exact ⟨c, hc, fun v w hv => (H (E v) (E w) (by simpa using hv)).mono le_rfl
    fun g ⟨b, hb⟩ => ⟨b, by simp [ρ', conjRep_apply, hb]⟩⟩

/-! ### Base change -/

variable {G : Type*} [Group G] {m : ℕ} (τ : G →* Module.End ℚ (Fin m → ℚ))

variable (K : Type*) [Field K] [CharZero K]

/-- Extension of scalars for endomorphisms of `ℚ^m`. -/
def baseChange : Module.End ℚ (Fin m → ℚ) →+* Module.End K (Fin m → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := Fin m)).toRingEquiv.toRingHom.comp
    ((Rat.castHom K).mapMatrix.comp
      (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin m)).symm.toRingEquiv.toRingHom)

/-- The image of a rational vector. -/
def up (x : Fin m → ℚ) : Fin m → K := fun i => x i

/-- The base change of `τ`. -/
def repK : G →* Module.End K (Fin m → K) := (baseChange K).toMonoidHom.comp τ

variable {K τ}

theorem repK_apply (g : G) (x : Fin m → K) :
    repK τ K g x = (LinearMap.toMatrix' (τ g)).map (Rat.castHom K) *ᵥ x := rfl

theorem repK_up (g : G) (x : Fin m → ℚ) : repK τ K g (up K x) = up K (τ g x) := by
  ext i
  have := RingHom.map_mulVec (Rat.castHom K) (LinearMap.toMatrix' (τ g)) x i
  rw [LinearMap.toMatrix'_mulVec] at this
  exact this.symm

theorem up_add (x y : Fin m → ℚ) : up K (x + y) = up K x + up K y := by ext; simp [up]
theorem up_sub (x y : Fin m → ℚ) : up K (x - y) = up K x - up K y := by ext; simp [up]
theorem up_zero : up K (0 : Fin m → ℚ) = 0 := by ext; simp [up]
theorem up_smul (a : ℚ) (x : Fin m → ℚ) : up K (a • x) = (a : K) • up K x := by ext; simp [up]

theorem eq_zero_of_up {W : Type*} [AddCommGroup W] [Module K W] {L : (Fin m → K) →ₗ[K] W}
    (h : ∀ x, L (up K x) = 0) : L = 0 := (Pi.basisFun K (Fin m)).ext fun i => by
  have : up K (Pi.single i (1 : ℚ)) = Pi.single i 1 := by
    ext j; by_cases hj : j = i <;> simp [up, hj]
  simpa [this] using h (Pi.single i 1)

theorem pf_up {R : Rigid G} {F : G → Fin m → ℚ} (h : R.PF ℚ F) :
    R.PF K fun g => up K (F g) := pf_pi fun i => by
  have h1 : (fun g => F g i) ∈ R.spanK ℚ := h (LinearMap.proj i)
  have : R.spanK ℚ ≤ ((R.spanK K).restrictScalars ℚ).comap
      ((Rat.castHom K).toAddMonoidHom.compLeft G |>.toRatLinearMap) := by
    rw [Rigid.spanK, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact R.lift_mem hf
  exact this h1

/-! ### The local module -/

section Local
variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [CharZero K]
  {R : Rigid G}

/-- Vectors with bounded orbit. -/
def bdd (σ : G →* Module.End K (Fin m → K)) : Submodule K (Fin m → K) where
  carrier := {x | ∃ C : ℝ, ∀ g, ‖σ g x‖ ≤ C}
  add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', fun g => by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩
  zero_mem' := ⟨0, fun g => by simp⟩
  smul_mem' c x := fun ⟨C, hC⟩ => ⟨‖c‖ * C, fun g => by
    rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩

theorem inv_bdd (σ : G →* Module.End K (Fin m → K)) : Inv σ (bdd σ) :=
  fun h x ⟨C, hC⟩ => ⟨C, fun g => by rw [← rep_mul_apply]; exact hC _⟩

/-- An irreducible summand on which the action is unbounded. -/
theorem exists_unb_summand (Cas : Casimir τ)
    (hunb : ∀ C : ℝ, ∃ g i j, C < ‖((LinearMap.toMatrix' (τ g) i j : ℚ) : K)‖) :
    ∃ (N : Submodule K (Fin m → K)) (π : Module.End K (Fin m → K)), N ≠ ⊥ ∧ Inv (repK τ K) N ∧
      EProj (repK τ K) N π ∧ (∀ P, P ≠ ⊥ → Inv (repK τ K) P → P ≤ N → P = N) ∧
      ∀ x ∈ N, x ∈ bdd (repK τ K) → x = 0 := by
  obtain ⟨πb, hb⟩ := Cas.exists_eproj (baseChange K) (inv_bdd (repK τ K))
  let C := LinearMap.ker πb
  have hC : Inv (repK τ K) C := fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (hb.comm g x).trans (by rw [hx, map_zero])
  have hC0 : C ≠ ⊥ := fun h0 => by
    have hall : ∀ x, x ∈ bdd (repK τ K) := fun x => by
      have : x - πb x ∈ C := by
        rw [LinearMap.mem_ker, map_sub, hb.fix _ (hb.mem x), sub_self]
      rw [h0, Submodule.mem_bot, sub_eq_zero] at this
      exact this ▸ hb.mem x
    choose B hB using fun j : Fin m => hall (Pi.single j 1)
    obtain ⟨g, i, j, hg⟩ := hunb (∑ j, |B j|)
    have h1 : ‖((LinearMap.toMatrix' (τ g) i j : ℚ) : K)‖ ≤ B j := by
      refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ i).trans (hB j g))
      rw [repK_apply, Matrix.mulVec_single_one]; rfl
    exact hg.not_ge (h1.trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (mem_univ j))))
  obtain ⟨N, ⟨hN0, hNC, hN⟩, hmin⟩ := exists_min_sub
    (P := fun N => N ≠ ⊥ ∧ N ≤ C ∧ Inv (repK τ K) N) ⟨C, hC0, le_rfl, hC⟩
  obtain ⟨π, hπ⟩ := Cas.exists_eproj (baseChange K) hN
  exact ⟨N, π, hN0, hN, hπ, fun P h1 h2 h3 => hmin P ⟨h1, h3.trans hNC, h2⟩ h3,
    fun x hx hxb => (hb.fix x hxb).symm.trans (hNC hx)⟩

/-- The action on cocycles. -/
def cocAct (h : G) : Module.End K (G → Fin m → K) where
  toFun F g := F (g * h) - F h
  map_add' F F' := by ext g i; simp; ring
  map_smul' c F := by ext g i; simp [mul_sub]

/-- Principal cocycles. -/
def princ (σ : G →* Module.End K (Fin m → K)) : (Fin m → K) →ₗ[K] (G → Fin m → K) where
  toFun x g := σ g x - x
  map_add' x y := by ext g i; simp; ring
  map_smul' c x := by ext g i; simp [mul_sub]

variable (R) in
/-- Polynomial cocycles with values in `N`. -/
def cocs (σ : G →* Module.End K (Fin m → K)) (N : Submodule K (Fin m → K)) :
    Submodule K (G → Fin m → K) where
  carrier := {F | IsCoc σ F ∧ (∀ g, F g ∈ N) ∧ R.PF K F}
  add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨fun g h => by
      simp only [Pi.add_apply, a g h, a' g h, map_add]; abel,
    fun g => N.add_mem (b g) (b' g), c.add c'⟩
  zero_mem' := ⟨fun g h => by simp, fun g => N.zero_mem, Rigid.PF.const 0⟩
  smul_mem' c F := fun ⟨a, b, d⟩ => ⟨fun g h => by
      simp only [Pi.smul_apply, a g h, map_smul, smul_add],
    fun g => N.smul_mem c (b g), d.map (c • LinearMap.id)⟩

/-- The conclusion for cocycles. -/
def CocEscapes (Ω : Finset G) (R : Rigid G) (τ : G →* Module.End ℚ (Fin m → ℚ)) (c : ℝ) :
    Prop := ∀ κ κ' : G → Fin m → ℚ, IsCoc τ κ → R.PF ℚ κ → κ ≠ 0 →
      Escapes Ω c fun g => ∃ a : ℚ, ∀ h, κ (h * g) - κ g = a • κ' h

theorem cocEscapes_local {Ω : Finset G} (hΩ : GenSet Ω) (hτ : Irred τ) (hP : R.PRep τ)
    (hunb : ∀ C : ℝ, ∃ g i j, C < ‖((LinearMap.toMatrix' (τ g) i j : ℚ) : K)‖) :
    ∃ c > 0, CocEscapes Ω R τ c := by
  obtain ⟨Cas⟩ := nonempty_casimir hτ
  obtain ⟨N, π, hN0, hN, hπ, hmin, hNb⟩ := exists_unb_summand Cas hunb
  set σ := repK τ K with hσ
  have hσP : R.PRep σ := fun x => (pf_sum univ fun j =>
    (pf_up (K := K) (hP (Pi.single j 1))).map (x j • LinearMap.id)).congr fun g => by
      conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
      refine sum_congr rfl fun j _ => ?_
      have : up K (Pi.single j (1 : ℚ)) = Pi.single j 1 := by
        ext i; by_cases hi : i = j <;> simp [up, hi]
      rw [map_smul, ← this, repK_up]; rfl
  set X := cocs R σ N
  have hpr : ∀ x ∈ N, princ σ x ∈ X := fun x hx => ⟨fun g h => by
      change σ (g * h) x - x = σ g x - x + σ g (σ h x - x)
      rw [rep_mul_apply, map_sub]; abel,
    fun g => N.sub_mem (hN g x hx) hx, (hσP x).sub (Rigid.PF.const x)⟩
  have hact : ∀ F ∈ X, ∀ h, cocAct h F = F + princ σ (F h) := fun F hF h => funext fun g => by
    change F (g * h) - F h = F g + (σ g (F h) - F h)
    rw [hF.1]; abel
  have hXinv : ∀ h, ∀ F ∈ X, cocAct h F ∈ X := fun h F hF => by
    rw [hact F hF]; exact X.add_mem hF (hpr _ (hF.2.1 h))
  let ρ : G →* Module.End K X :=
    { toFun := fun h => (cocAct h).restrict (hXinv h)
      map_one' := by
        ext ⟨F, hF⟩ g i
        change (F (g * 1) - F 1) i = F g i
        rw [mul_one, hF.1.one, sub_zero]
      map_mul' := fun h h' => by
        ext ⟨F, hF⟩ g i
        change (F (g * (h * h')) - F (h * h')) i =
          ((F (g * h * h') - F h') - (F (h * h') - F h')) i
        rw [mul_assoc, sub_sub_sub_cancel_right] }
  let ι : N →ₗ[K] X := (princ σ ∘ₗ N.subtype).codRestrict X fun x => hpr x x.2
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hfix : ∀ g, σ g x = x := fun g => sub_eq_zero.1
      (congrFun (congrArg Subtype.val hx) g : σ g x - x = 0)
    exact Subtype.ext (hNb x x.2 ⟨‖(x : Fin m → K)‖, fun g => by rw [hfix]⟩)
  have hdiff : ∀ h (F : X), ρ h F - F = ι ⟨F.1 h, F.2.2.1 h⟩ := fun h F =>
    Subtype.ext (sub_eq_of_eq_add' (hact F.1 F.2 h))
  have hρ : R.PRep ρ := fun F =>
    ((Rigid.PF.const F).add ((pf_of_comp (F := fun h => (⟨F.1 h, F.2.2.1 h⟩ : N))
      N.injective_subtype F.2.2.2).map ι)).congr fun h => by rw [← hdiff, add_sub_cancel]
  have : FiniteDimensional K X := by
    let ev : X →ₗ[K] (Ω → Fin m → K) := LinearMap.pi fun s => LinearMap.proj s.1 ∘ₗ X.subtype
    refine FiniteDimensional.of_injective ev ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun F hF => Subtype.ext (F.2.1.eq_zero hΩ fun g hg => congrFun hF ⟨g, hg⟩)
  obtain ⟨L, hL⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  let σN := subRep σ N hN
  have hρι : ∀ h (y : N), ρ h (ι y) = ι (σN h y) := fun h y => Subtype.ext <|
    funext fun g => by
      change (σ (g * h) y - y) - (σ h y - y) = σ g (σ h y) - σ h y
      rw [rep_mul_apply]; abel
  obtain ⟨c, hc, H⟩ := escapes_abstract hΩ hρ (N := LinearMap.range ι)
    (by rintro g _ ⟨y, rfl⟩; exact ⟨_, (hρι g y).symm⟩)
    (fun g F => ⟨_, (hdiff g F).symm⟩)
    (fun P hP0 hPi => by
      let Q := (P.comap ι).map N.subtype
      have hQ : Q = N := hmin Q (fun h0 => by
          obtain ⟨F, hF, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
          refine hF0 (Subtype.ext (funext fun g => ?_))
          have : F.1 g ∈ Q := ⟨⟨F.1 g, F.2.2.1 g⟩, show ι _ ∈ P by
            rw [← hdiff]; exact P.sub_mem (hPi g F hF) hF, rfl⟩
          rwa [h0] at this)
        (by rintro g _ ⟨y, hy, rfl⟩
            exact ⟨_, show ι _ ∈ P by rw [← hρι]; exact hPi g _ hy, rfl⟩)
        (Submodule.map_subtype_le _ _)
      rintro _ ⟨y, rfl⟩
      obtain ⟨y', hy', e⟩ : (y : Fin m → K) ∈ Q := hQ.symm ▸ y.2
      rwa [← Subtype.ext e])
    (x := ι ⟨x, hx⟩) ⟨_, rfl⟩ (N.subtype ∘ₗ L) fun C => by
      by_contra hC; push Not at hC
      refine hx0 (hNb x hx ⟨C, fun g => ?_⟩)
      have := hC g
      have e : L (ι (σN g ⟨x, hx⟩)) = σN g ⟨x, hx⟩ := LinearMap.congr_fun hL _
      rwa [hρι, LinearMap.comp_apply, e] at this
  -- rational cocycles survive the projection
  have hinj : ∀ y : Fin m → ℚ, π (up K y) = 0 → y = 0 := by
    let Q : Submodule ℚ (Fin m → ℚ) :=
      { carrier := {y | π (up K y) = 0}
        add_mem' := fun {a b} ha hb => by
          change π (up K (a + b)) = 0; rw [up_add, map_add, ha, hb, add_zero]
        zero_mem' := by change π (up K 0) = 0; rw [up_zero, map_zero]
        smul_mem' := fun c a ha => by
          change π (up K (c • a)) = 0; rw [up_smul, map_smul, ha, smul_zero] }
    rcases hτ.2 Q (fun g y hy => by
        change π (up K (τ g y)) = 0
        rw [← repK_up]; exact (hπ.comm g _).trans (by rw [show π (up K y) = 0 from hy, map_zero]))
      with h | h
    · intro y hy; have : y ∈ Q := hy; rwa [h] at this
    · have : π = 0 := eq_zero_of_up fun y => (show y ∈ Q from h ▸ trivial)
      exact absurd (by rw [← hπ.fix x hx, this]; rfl) hx0
  refine ⟨c, hc, fun κ κ' hκ hκP hκ0 => ?_⟩
  let Ψ : (G → Fin m → ℚ) → G → Fin m → K := fun κ g => π (up K (κ g))
  have hΨ : Ψ κ ∈ X := ⟨fun g h => by
      change π (up K (κ (g * h))) = π (up K (κ g)) + σ g (π (up K (κ h)))
      rw [hκ, up_add, map_add, ← repK_up]; exact congrArg _ (hπ.comm g _),
    fun g => hπ.mem _, (pf_up hκP).map π⟩
  have hΨ0 : (⟨Ψ κ, hΨ⟩ : X) ≠ 0 := fun h => hκ0 (funext fun g =>
    hinj _ (congrFun (congrArg Subtype.val h) g))
  have key : ∀ g (a : ℚ), (∀ h, κ (h * g) - κ g = a • κ' h) →
      (ρ g ⟨Ψ κ, hΨ⟩ : G → Fin m → K) = (a : K) • Ψ κ' := fun g a ha => funext fun h => by
    change π (up K (κ (h * g))) - π (up K (κ g)) = (a : K) • π (up K (κ' h))
    rw [← map_sub, ← up_sub, ha, up_smul, map_smul]
  by_cases h' : Ψ κ' ∈ X
  · exact (H _ ⟨_, h'⟩ hΨ0).mono le_rfl fun g ⟨a, ha⟩ => ⟨a, Subtype.ext (key g a ha)⟩
  · refine escapes_false Ω c fun g ⟨a, ha⟩ => h' ?_
    have ha0 : (a : K) ≠ 0 := by
      rintro e; exact rep_ne_zero ρ g hΨ0 (Subtype.ext (by rw [key g a ha, e, zero_smul]; rfl))
    have := X.smul_mem (a : K)⁻¹ (ρ g ⟨Ψ κ, hΨ⟩).2
    rwa [key g a ha, inv_smul_smul₀ ha0] at this

end Local

/-- **Escape for cocycles.** For a nontrivial irreducible rational representation with
polynomial coefficients, the walk escapes exponentially from the event that a fixed nonzero
cocycle is moved to a multiple of another. -/
theorem cocEscapes {Ω : Finset G} (hΩ : GenSet Ω) {R : Rigid G} (hτ : Irred τ)
    (hP : R.PRep τ) (hnt : ∃ g, τ g ≠ 1) : ∃ c > 0, CocEscapes Ω R τ c := by
  classical
  let A : G → Matrix (Fin m) (Fin m) ℚ := fun g => LinearMap.toMatrix' (τ g)
  let D : ℕ := ∏ g ∈ Ω, ∏ i, ∏ j, (A g i j).den
  have hD : D ≠ 0 := by simp [D, prod_eq_zero_iff, Rat.den_nz]
  have hgen : ∀ g ∈ Ω, ∀ i j, A g i j ∈ sint D := fun g hg i j => ⟨1, by
    rw [pow_one]
    exact (dvd_prod_of_mem (fun j => (A g i j).den) (mem_univ j)).trans
      ((dvd_prod_of_mem (fun i => ∏ j, (A g i j).den) (mem_univ i)).trans
        (dvd_prod_of_mem (fun g => ∏ i, ∏ j, (A g i j).den) hg))⟩
  have hall : ∀ g i j, A g i j ∈ sint D := hΩ.induction (P := fun g => ∀ i j, A g i j ∈ sint D)
    (fun i j => by
      simp only [A, map_one, LinearMap.toMatrix'_one, Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _])
    fun g hg h ih i j => by
      simp only [A, map_mul, LinearMap.toMatrix'_mul, Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hgen g hg i k) (ih k j)
  let S : Set ℚ := {x | ∃ g i j, A g i j = x}
  have hS : S.Infinite := fun hfin => by
    obtain ⟨g, hg⟩ := hnt
    refine hg (hP.eq_one_of_finite ?_ g)
    have : Finite S := hfin.to_subtype
    refine (Set.finite_range fun B : Fin m → Fin m → S =>
      Matrix.toLin' (Matrix.of fun i j => (B i j : ℚ))).subset ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨fun i j => ⟨A h i j, h, i, j, rfl⟩, Matrix.toLin'_toMatrix' _⟩
  refine exists_place hD (S := S) (by rintro _ ⟨g, i, j, rfl⟩; exact hall g i j) hS
    fun K _ _ _ hK => cocEscapes_local (K := K) hΩ hτ hP fun C => ?_
  obtain ⟨_, ⟨g, i, j, rfl⟩, h⟩ := hK C
  exact ⟨g, i, j, h⟩

end
end Calculus.Esc
