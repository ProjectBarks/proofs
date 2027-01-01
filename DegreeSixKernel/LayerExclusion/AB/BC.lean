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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Graded
public import DegreeSixKernel.LayerExclusion.AB.Eig
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Base change, eigenspaces and the graded rank bound. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

open Finset Module Submodule LinearMap LayerExclusion.L
open scoped TensorProduct

/-- The rank of `(c - 1)(s - 1)` on the fixed vectors of `t`. -/
noncomputable def rk2 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (t s c : End k V) : ℕ :=
  finrank k (range (((c - 1) * (s - 1) : End k V) ∘ₗ (ker (t - 1)).subtype))

section BaseChange

variable {F V W L : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] [Field L] [_root_.Algebra F L]

theorem finrank_range_baseChange_le [FiniteDimensional F W] (f : V →ₗ[F] W) :
    finrank L (range (f.baseChange L)) ≤ finrank F (range f) := by
  have : f.baseChange L = (range f).subtype.baseChange L ∘ₗ f.rangeRestrict.baseChange L := by
    rw [← baseChange_comp]; rfl
  rw [this, ← finrank_baseChange (R := L) (S := F) (M' := range f)]
  exact (finrank_mono (range_comp_le_range _ _)).trans (finrank_range_le _)

/-- Extending scalars does not increase `rk2`. -/
theorem rk2_baseChange_le [FiniteDimensional F V] (t s c : End F V) :
    rk2 (t.baseChange L) (s.baseChange L) (c.baseChange L) ≤ rk2 t s c := by
  set K := ker (t - 1)
  set f := ((c - 1) * (s - 1) : End F V) ∘ₗ K.subtype
  refine le_trans (finrank_mono ?_) (finrank_range_baseChange_le f)
  rintro _ ⟨⟨w, hw⟩, rfl⟩
  have hw' : w ∈ ker ((t - 1 : End F V).baseChange L) := by
    rwa [baseChange_sub, baseChange_one]
  have : w ∈ range (K.subtype.baseChange L) := by
    have := Module.Flat.ker_lTensor_eq (R := F) L L (t - 1 : End F V)
    exact (SetLike.ext_iff.1 this w).1 hw'
  obtain ⟨z, rfl⟩ := this
  exact ⟨z, by simp [f, baseChange_comp, baseChange_sub, baseChange_mul, baseChange_one]⟩

end BaseChange

section Rep

variable {F V U : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup U]

/-- An action of the additive group `U` on `V`. -/
structure URep (F V U : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup U] where
  op : U → End F V
  zero : op 0 = 1
  add : ∀ x y, op (x + y) = op x * op y

namespace URep

variable (ρ : URep F V U)

theorem op_add (x y : U) (v : V) : ρ.op (x + y) v = ρ.op x (ρ.op y v) := by rw [ρ.add]; rfl
theorem op_zero (v : V) : ρ.op 0 v = v := by rw [ρ.zero]; rfl
theorem op_comm (x y : U) (v : V) : ρ.op x (ρ.op y v) = ρ.op y (ρ.op x v) := by
  rw [← op_add, ← op_add, add_comm]

/-- `S` carries eigenvectors of character `χ` to eigenvectors of character `χ ∘ β`. -/
def Twists (S : End F V) (β : U →+ U) : Prop := ∀ x v, ρ.op x (S v) = S (ρ.op (β x) v)

/-- Extension of scalars. -/
noncomputable def bc (L : Type*) [Field L] [_root_.Algebra F L] : URep L (L ⊗[F] V) U where
  op x := (ρ.op x).baseChange L
  zero := by rw [ρ.zero, baseChange_one]
  add x y := by rw [ρ.add, baseChange_mul]

theorem Twists.bc {ρ : URep F V U} {S : End F V} {β : U →+ U} (h : ρ.Twists S β)
    (L : Type*) [Field L] [_root_.Algebra F L] : (ρ.bc L).Twists (S.baseChange L) β := by
  intro x v
  have : ρ.op x * S = S * ρ.op (β x) := LinearMap.ext (h x)
  have := congrArg (LinearMap.baseChange L) this
  rw [baseChange_mul, baseChange_mul] at this
  exact congr($this v)

/-- The joint eigenspace of `χ`. -/
def eig (χ : AddChar U F) : Submodule F V := ⨅ x, (ρ.op x).eigenspace (χ x)

theorem mem_eig {χ : AddChar U F} {v : V} : v ∈ ρ.eig χ ↔ ∀ x, ρ.op x v = χ x • v := by
  simp [eig, mem_iInf]

theorem iSupIndep_eig : iSupIndep ρ.eig := by
  have h := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo ρ.op fun i j μ =>
    End.mapsTo_maxGenEigenspace_of_comm (show Commute (ρ.op j) (ρ.op i) from LinearMap.ext (ρ.op_comm j i)) μ
  exact (h.comp DFunLike.coe_injective).mono fun χ =>
    iInf_mono fun x => End.eigenspace_le_maxGenEigenspace

theorem Twists.mem_eig {ρ : URep F V U} {S : End F V} {β : U →+ U} (h : ρ.Twists S β)
    {χ : AddChar U F} {v : V} (hv : v ∈ ρ.eig χ) : S v ∈ ρ.eig (χ.compAddMonoidHom β) :=
  ρ.mem_eig.2 fun x => by rw [h, ρ.mem_eig.1 hv, map_smul]; rfl

/-- The sum of `ρ x` over a finite subgroup. -/
noncomputable def avg (N : AddSubgroup U) [Fintype N] : End F V := ∑ x : N, ρ.op x

theorem op_avg (N : AddSubgroup U) [Fintype N] {x : U} (hx : x ∈ N) :
    ρ.op x * ρ.avg N = ρ.avg N := by
  rw [avg, mul_sum]
  simp only [← ρ.add]
  exact Fintype.sum_equiv (Equiv.addLeft (⟨x, hx⟩ : N)) _ _ fun _ => rfl

theorem avg_op (N : AddSubgroup U) [Fintype N] {x : U} (hx : x ∈ N) :
    ρ.avg N * ρ.op x = ρ.avg N := by
  refine Eq.trans ?_ (ρ.op_avg N hx)
  exact (Commute.sum_left _ _ _ fun (y : N) _ =>
    (show Commute (ρ.op y) (ρ.op x) from LinearMap.ext (ρ.op_comm y x))).eq

/-- A joint eigenvector whose character is nontrivial on `N`. -/
theorem exists_eig [IsAlgClosed F] [FiniteDimensional F V] [Fintype U] (N : AddSubgroup U)
    [Fintype N] (hN : (Fintype.card N : F) ≠ 0) (hne : ρ.avg N ≠ (Fintype.card N : F) • 1) :
    ∃ χ : AddChar U F, (∃ x ∈ N, χ x ≠ 1) ∧ ρ.eig χ ≠ ⊥ := by
  have hP : ker (ρ.avg N) ≠ ⊥ := fun h => hne <| LinearMap.ext fun v => by
    have hinj := ker_eq_bot.1 h
    apply hinj
    change (ρ.avg N * ρ.avg N) v = _
    have : ρ.avg N * ρ.avg N = (Fintype.card N : F) • ρ.avg N := by
      conv_lhs => rw [show ρ.avg N * ρ.avg N = (∑ x : N, ρ.op x) * ρ.avg N from rfl]
      rw [sum_mul, sum_congr rfl fun x _ => ρ.op_avg N x.2, sum_const, card_univ,
        Nat.cast_smul_eq_nsmul]
    rw [this]; simp
  have hst : ∀ x, ∀ v ∈ ker (ρ.avg N), ρ.op x v ∈ ker (ρ.avg N) := fun x v hv => by
    have : ρ.avg N * ρ.op x = ρ.op x * ρ.avg N := by
      rw [avg, sum_mul, mul_sum]
      exact sum_congr rfl fun y _ => by rw [← ρ.add, ← ρ.add, add_comm]
    rw [mem_ker] at hv ⊢
    change (ρ.avg N * ρ.op x) v = 0
    rw [this]; change ρ.op x (ρ.avg N v) = 0; rw [hv, map_zero]
  obtain ⟨w, hw, hw0, hχ⟩ := exists_common_eig ρ.op ρ.op_comm univ _ hP hst
  choose χ hχ using fun x => hχ x (mem_univ x)
  have hinj := smul_left_injective F hw0
  let χ' : AddChar U F :=
    { toFun := χ
      map_zero_eq_one' := hinj (show χ 0 • w = (1 : F) • w by rw [← hχ, op_zero, one_smul])
      map_add_eq_mul' := fun x y => hinj (show χ (x + y) • w = (χ x * χ y) • w by
        rw [← hχ, op_add, hχ, map_smul, hχ, smul_smul, mul_comm]) }
  refine ⟨χ', ?_, (Submodule.ne_bot_iff _).2 ⟨w, ρ.mem_eig.2 hχ, hw0⟩⟩
  by_contra hc
  push Not at hc
  have : ρ.avg N w = (Fintype.card N : F) • w := by
    rw [avg, LinearMap.sum_apply, sum_congr rfl fun (x : N) _ =>
      (show ρ.op x w = w by rw [hχ, show χ x = 1 from hc x x.2, one_smul]),
      sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  rw [mem_ker.1 hw] at this
  exact hw0 ((smul_eq_zero.1 this.symm).resolve_left hN)

end URep

end Rep

/-- `le_rank_quad` with nonzero components required only on `S`. -/
theorem le_rank_quad' {G : Type*} [CommGroup G] [Finite G] {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {Z : G → Submodule k V} (hZ : iSupIndep Z)
    {S : Finset G} (hne : ∀ x ∈ S, Z x ≠ ⊥) {t s c : Module.End k V} {a b : G} {σ : G → G}
    (hS : IsQuadFamily a b σ S) (hσ : ∀ x y, cyc a x = cyc a y → cyc a (σ x) = cyc a (σ y))
    (ht : ∀ x, ∀ w ∈ Z x, t w ∈ Z (a * x)) (hs : ∀ x, ∀ w ∈ Z x, s w ∈ Z (b * x))
    (hc : ∀ x, ∀ w ∈ Z x, c w ∈ Z (σ x))
    (hfix : ∀ x, ∀ w ∈ Z x, (t ^ orderOf a) w = w) :
    S.card ≤ finrank k (LinearMap.range
      (((c - 1) * (s - 1) : Module.End k V) ∘ₗ (LinearMap.ker (t - 1)).subtype)) := by
  classical
  have hw' : ∀ x, ∃ w ∈ Z x, x ∈ S → w ≠ 0 := fun x => by
    by_cases h : x ∈ S
    · obtain ⟨w, h1, h2⟩ := (Submodule.ne_bot_iff (Z x)).1 (hne x h)
      exact ⟨w, h1, fun _ => h2⟩
    · exact ⟨0, zero_mem _, fun h' => absurd h' h⟩
  choose w hw hw0 using hw'
  set r := orderOf a with hr
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have : 0 < r := orderOf_pos a; omega⟩
  let u : S → V := fun x => orbitSum t r (w x)
  have hu : ∀ x, u x ∈ LinearMap.ker (t - 1) := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact orbitSum_fixed (hfix _ _ (hw _))
  let f : S → V := fun x => ((c - 1) * (s - 1) : Module.End k V) (u x)
  -- the sum of the components away from `S`
  let R : Submodule k V := ⨆ y ∈ {y : G | y ∉ S}, Z y
  have hR : ∀ y, y ∉ S → ∀ z ∈ Z y, z ∈ R := fun y hy z hz =>
    (le_iSup₂ (f := fun y (_ : y ∈ {y : G | y ∉ S}) => Z y) y hy) hz
  have hnot : ∀ x ∈ S, ∀ (p : Bool × Bool) (y : G), p ≠ (false, false) →
      cyc a y = cyc a (quad b σ x p) → y ∉ S := fun x hx p y hp h hy =>
    hp (hS.cyc_eq hx hy (q := (false, false)) h.symm).2
  have hfu : ∀ x : S, f x - w x ∈ R := by
    rintro ⟨x, hx⟩
    have h1 : u ⟨x, hx⟩ - w x ∈ R := by
      simp only [u, orbitSum, hm, sum_range_succ', pow_zero, one_apply_eq_self,
        add_sub_cancel_right]
      refine R.sum_mem fun j hj => hR _ (fun hy => ?_) _ (pow_apply_mem ht (j + 1) (hw x))
      have := (hS.cyc_eq hy hx (p := (false, false)) (q := (false, false))
        (cyc_pow_mul a x (j + 1))).1
      rw [mul_eq_right] at this
      have := orderOf_le_of_pow_eq_one (Nat.succ_pos j) this
      rw [Finset.mem_range] at hj; omega
    have hsum : ∀ (T : Module.End k V) (τ : G → G) (p : Bool × Bool), p ≠ (false, false) →
        (∀ y, ∀ z ∈ Z y, T z ∈ Z (τ y)) →
        (∀ j, cyc a (τ (a ^ j * x)) = cyc a (quad b σ x p)) → T (u ⟨x, hx⟩) ∈ R := by
      intro T τ p hp hT hτ
      simp only [u, orbitSum, map_sum]
      exact R.sum_mem fun j _ => hR _ (hnot x hx p _ hp (hτ j)) _
        (hT _ _ (pow_apply_mem ht j (hw x)))
    have h2 := hsum s (b * ·) (false, true) (by simp) hs
      fun j => cyc_mul_congr b (cyc_pow_mul a x j)
    have h3 := hsum c σ (true, false) (by simp) hc fun j => hσ _ _ (cyc_pow_mul a x j)
    have h4 := hsum (c * s) (fun y => σ (b * y)) (true, true) (by simp)
      (fun y z hz => hc _ _ (hs y z hz))
      fun j => hσ _ _ (cyc_mul_congr b (cyc_pow_mul a x j))
    have : f ⟨x, hx⟩ - w x = (c * s) (u ⟨x, hx⟩) - c (u ⟨x, hx⟩) - s (u ⟨x, hx⟩) +
        (u ⟨x, hx⟩ - w x) := by
      simp only [f, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
      abel
    rw [this]
    exact R.add_mem (R.sub_mem (R.sub_mem h4 h3) h2) h1
  have hli : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro l hl x
    by_contra hx
    have hrest : ∑ y ∈ univ.erase x, l y • w y ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y :=
      Submodule.sum_mem _ fun y hy =>
        (le_iSup₂ (f := fun y (_ : y ∈ {y : G | y ≠ x}) => Z y) y
          fun e => (mem_erase.1 hy).1 (Subtype.ext e)) ((Z _).smul_mem _ (hw y))
    have hdiff : ∑ y, l y • (f y - w y) ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y :=
      (biSup_mono fun y hy e => hy (e ▸ x.2) :
        R ≤ ⨆ y ∈ {y : G | y ≠ x}, Z y) (R.sum_mem fun y _ => R.smul_mem _ (hfu y))
    have hmem : l x • w x ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y := by
      have : l x • w x = ∑ y, l y • f y - ∑ y, l y • (f y - w y) -
          ∑ y ∈ univ.erase x, l y • w y := by
        rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ x)]
        simp [smul_sub]
      rw [this, hl]
      exact sub_mem (sub_mem (zero_mem _) hdiff) hrest
    have := (Submodule.disjoint_def.1 (hZ.disjoint_biSup (x := (x : G))
      (y := {y : G | y ≠ x}) (by simp))) _ ((Z _).smul_mem _ (hw x)) hmem
    exact (smul_eq_zero.1 this).elim hx (hw0 x x.2)
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = finrank k (Submodule.span k (Set.range f)) := (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩; exact ⟨⟨u x, hu x⟩, rfl⟩))

end LayerExclusion.AB
end
