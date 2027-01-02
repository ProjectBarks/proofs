/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
ArtinConjecture/GaloisFields/GroupTheory/JordanTheorem/, licensed under the Apache License, Version 2.0.
Modifications: selected declarations were copied into one module under a new
namespace, with new imports and a module header.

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

public import SuperApproximation.Definitions

/-!
# Jordan's theorem on finite subgroups of `GL_n(ℂ)`

Copied and adapted from constantterm/gln,
`ArtinConjecture/GaloisFields/GroupTheory/JordanTheorem/` (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Jordan

open Matrix

section
open scoped MatrixOrder ComplexOrder


theorem exists_conj_mem_unitary_of_finite (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) (hG : Finite G) :
    ∃ X : GL (Fin n) ℂ, ∀ g ∈ G,
      ((X * g * X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
        unitary (Matrix (Fin n) (Fin n) ℂ) := by
  classical
  have := Fintype.ofFinite G
  let f : G → Matrix (Fin n) (Fin n) ℂ := fun h => ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let M : Matrix (Fin n) (Fin n) ℂ := ∑ h : G, (f h)ᴴ * f h
  have hMpd : M.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro h _
    apply Matrix.PosDef.conjTranspose_mul_self
    exact Matrix.mulVec_injective_iff_isUnit.2 (Units.isUnit _)
  have hinv : ∀ g ∈ G, star (g : Matrix (Fin n) (Fin n) ℂ) * M * g = M := by
    intro g hg
    simp only [M, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ ?_
    intro h
    simp only [f, Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, conjTranspose_mul,
      star_eq_conjTranspose, Matrix.mul_assoc]
  obtain ⟨Y, hY, -, hYY⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hMpd.posSemidef.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hMpd.posSemidef.nonneg)
  have hYu : IsUnit Y := by
    have : IsUnit (Y * Y) := hYY ▸ hMpd.isUnit
    exact isUnit_of_mul_isUnit_left this
  refine ⟨hYu.unit, fun g hg => ?_⟩
  have hYs : star Y = Y := hY.star_eq
  set Yi : Matrix (Fin n) (Fin n) ℂ := ((hYu.unit⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hYi
  have h1 : Y * Yi = 1 := by
    have := Units.mul_inv hYu.unit
    simpa [hYi] using this
  have h2 : ((hYu.unit * g * hYu.unit⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Y * g * Yi := by
    simp [hYi]
  rw [h2]
  show _ ∈ Matrix.unitaryGroup (Fin n) ℂ
  rw [Matrix.mem_unitaryGroup_iff']
  calc star (Y * (g : Matrix (Fin n) (Fin n) ℂ) * Yi) * (Y * g * Yi)
      = star Yi * (star (g : Matrix (Fin n) (Fin n) ℂ) * (Y * Y) * g) * Yi := by
        simp only [star_mul, hYs, Matrix.mul_assoc]
    _ = star Yi * star Y := by rw [hYY, hinv g hg, ← hYY, hYs, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = 1 := by rw [← star_mul, h1, star_one]

end

section
open scoped Matrix.Norms.L2Operator


variable {n : ℕ}

theorem norm_mul_unitary_matrix (x u : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖x * u‖ = ‖x‖ :=
  CStarRing.norm_mul_coe_unitary x ⟨u, hu⟩

theorem norm_unitary_mul_matrix (u x : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖u * x‖ = ‖x‖ :=
  CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ x

theorem nss (K : Subgroup (GL (Fin n) ℂ)) [Finite K]
    (hK : ∀ k ∈ K, ‖((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1) :
    ∀ k ∈ K, k = 1 := by
  classical
  have := Fintype.ofFinite K
  set N : ℕ := Fintype.card K with hNdef
  have hN : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Matrix (Fin n) (Fin n) ℂ := ∑ k : K, ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
    with hS
  have hmul : ∀ h ∈ K, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * S = S := by
    intro h hh
    rw [hS, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : K)) _ _ (fun k => by simp)
  set p : Matrix (Fin n) (Fin n) ℂ := ((N:ℂ)⁻¹) • S with hp_def
  have hp : ∀ h ∈ K, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * p = p := by
    intro h hh
    rw [hp_def, Matrix.mul_smul, hmul h hh]
  have hSp : S * p = (N:ℂ) • p := by
    rw [hS, Finset.sum_mul, Finset.sum_congr rfl (fun (k : K) _ => hp (k : GL (Fin n) ℂ) k.prop),
      Finset.sum_const, Finset.card_univ, ← hNdef, ← Nat.cast_smul_eq_nsmul ℂ]
  have hpp : p * p = p := by
    calc p * p = ((N:ℂ)⁻¹) • (S * p) := by rw [hp_def, Matrix.smul_mul]
      _ = p := by rw [hSp, smul_smul, inv_mul_cancel₀ hNc, one_smul]
  set q : Matrix (Fin n) (Fin n) ℂ := 1 - p with hq_def
  have hqq : q * q = q := by
    rw [hq_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpp, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have hq : q = ((N:ℂ)⁻¹) • ∑ k : K, (1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← hS, ← hp_def, hq_def]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, ← hNdef, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hNc, one_smul]
  have hqn : ‖q‖ < 1 := by
    rw [hq, norm_smul]
    have h1 : ‖∑ k : K, (1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))‖ < N := by
      calc _ ≤ ∑ k : K, ‖1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ := norm_sum_le _ _
        _ < ∑ _k : K, (1:ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro k _
          rw [norm_sub_rev]
          exact hK k k.2
        _ = N := by simp [hNdef]
    have h2 : ‖((N:ℂ)⁻¹)‖ = (N:ℝ)⁻¹ := by simp
    rw [h2]
    calc (N:ℝ)⁻¹ * _ < (N:ℝ)⁻¹ * N := by gcongr
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hq0 : q = 0 := by
    have h1 : ‖q‖ ≤ ‖q‖ * ‖q‖ := by
      calc ‖q‖ = ‖q * q‖ := by rw [hqq]
        _ ≤ ‖q‖ * ‖q‖ := norm_mul_le _ _
    have : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
    exact norm_eq_zero.1 this
  have hp1 : p = 1 := by
    rw [hq_def, sub_eq_zero] at hq0
    exact hq0.symm
  intro k hk
  apply Units.ext
  rw [Units.val_one, ← Matrix.mul_one ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), ← hp1,
    hp k hk]



variable {n : ℕ}

theorem norm_commutator_sub_one_eq (c x y : GL (Fin n) ℂ) (hxy : c * (y * x) = x * y)
    (hu : ((y * x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖(c : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
      ‖(x : Matrix (Fin n) (Fin n) ℂ) * y - y * x‖ := by
  rw [← norm_mul_unitary_matrix _ _ hu, Matrix.sub_mul, Matrix.one_mul, ← Units.val_mul, hxy, Units.val_mul,
    Units.val_mul]

theorem comm_le (a b : Matrix (Fin n) (Fin n) ℂ) :
    ‖a * b - b * a‖ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := by
  have e : a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by noncomm_ring
  rw [e]
  calc _ ≤ ‖(a - 1) * (b - 1)‖ + ‖(b - 1) * (a - 1)‖ := norm_sub_le _ _
    _ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖b - 1‖ * ‖a - 1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem comm_le_u (a u : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖a * u - u * a‖ ≤ 2 * ‖a - 1‖ := by
  have e : a * u - u * a = (a - 1) * u - u * (a - 1) := by noncomm_ring
  rw [e]
  calc _ ≤ ‖(a - 1) * u‖ + ‖u * (a - 1)‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul_unitary_matrix _ _ hu, norm_unitary_mul_matrix _ _ hu]; ring

theorem small_comm (H : Subgroup (GL (Fin n) ℂ)) [Finite H]
    (hU : ∀ h ∈ H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ a ∈ H, ∀ b ∈ H, ‖(a : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 →
      ‖(b : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2 → a * b = b * a := by
  let d : GL (Fin n) ℂ → ℝ := fun g => ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖
  have wf : WellFounded (fun x y : H => d x < d y) := by
    have : IsTrans H (fun x y : H => d x < d y) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun x y : H => d x < d y) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ x : H, ∀ b ∈ H, d x < 1 / 2 → d b < 1 / 2 → (x : GL (Fin n) ℂ) * b = b * x := by
    intro x
    refine wf.induction (C := fun x : H => ∀ b ∈ H, d x < 1 / 2 → d b < 1 / 2 →
      (x : GL (Fin n) ℂ) * b = b * x) x ?_
    intro x ih b hb hx hbd
    rcases (norm_nonneg (((x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)).eq_or_lt with h0 | hpos
    · have : (x : GL (Fin n) ℂ) = 1 := by
        apply Units.ext
        rw [Units.val_one]
        exact sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      rw [this, one_mul, mul_one]
    set c : GL (Fin n) ℂ := x * b * (x : GL (Fin n) ℂ)⁻¹ * b⁻¹ with hc
    have hcH : c ∈ H := H.mul_mem (H.mul_mem (H.mul_mem x.2 hb) (H.inv_mem x.2)) (H.inv_mem hb)
    have hdc : d c < d x := by
      have e1 := norm_commutator_sub_one_eq c x b (by rw [hc]; group) (hU _ (H.mul_mem hb x.2))
      have e2 := comm_le ((x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (b : Matrix (Fin n) (Fin n) ℂ)
      show ‖(c : Matrix (Fin n) (Fin n) ℂ) - 1‖ < _
      rw [e1]
      have : 2 * d x * d b < d x := by nlinarith
      exact lt_of_le_of_lt e2 this
    have hcb : c * b = b * c := ih ⟨c, hcH⟩ hdc b hb (hdc.trans hx) hbd
    have hpow : ∀ j : ℤ, c ^ j * (b ^ j * x) = x * b ^ j := by
      intro j
      have e1 : (x : GL (Fin n) ℂ) * b * (x : GL (Fin n) ℂ)⁻¹ = c * b := by rw [hc]; group
      have e2 : (x : GL (Fin n) ℂ) * b ^ j * (x : GL (Fin n) ℂ)⁻¹ = c ^ j * b ^ j := by
        rw [← conj_zpow, e1, (Commute.mul_zpow hcb j)]
      calc c ^ j * (b ^ j * x) = (c ^ j * b ^ j) * x := by group
        _ = _ := by rw [← e2]; group
    let K : Subgroup (GL (Fin n) ℂ) := Subgroup.zpowers c
    have hKH : K ≤ H := (Subgroup.zpowers_le).2 hcH
    have : Finite K := Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
    have hK : ∀ k ∈ K, ‖((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 := by
      intro k hk
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
      have hbj : b ^ j ∈ H := H.zpow_mem hb j
      rw [norm_commutator_sub_one_eq (c ^ j) x (b ^ j) (hpow j) (hU _ (H.mul_mem hbj x.2))]
      calc _ ≤ 2 * d x := comm_le_u _ _ (hU _ hbj)
        _ < 1 := by linarith
    have hc1 : c = 1 := nss K hK c (Subgroup.mem_zpowers c)
    calc (x : GL (Fin n) ℂ) * b = c * (b * x) := by rw [hc]; group
      _ = b * x := by rw [hc1, one_mul]
  intro a ha b hb hab hbb
  exact key ⟨a, ha⟩ b hb hab hbb



theorem eq_inv_sub {n : ℕ} (g1 g2 : GL (Fin n) ℂ) :
    ((g1⁻¹ * g2 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1 =
      ((g1⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ((g2 : Matrix (Fin n) (Fin n) ℂ) - g1) := by
  rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem jordan_unitary (n : ℕ) : ∃ J : ℕ, ∀ H : Subgroup (GL (Fin n) ℂ), Finite H →
    (∀ h ∈ H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ)) →
    ∃ A : Subgroup (GL (Fin n) ℂ), A ≤ H ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      A.relIndex H ≤ J := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    (by norm_num : (0:ℝ) < 1 / 4)
  refine ⟨Nat.card t, fun H hH hU => ?_⟩
  let S : Set (GL (Fin n) ℂ) := {g | g ∈ H ∧ ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2}
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x :=
    fun x hx y hy => small_comm H hU x hx.1 y hy.1 hx.2 hy.2
  refine ⟨Subgroup.closure S, (Subgroup.closure_le _).2 (fun g hg => hg.1), ?_, ?_⟩
  · intro a ha b hb
    have := (Subgroup.isMulCommutative_closure (k := S) (fun x hx y hy _ => hcomm x hx y hy)).is_comm.comm (⟨a, ha⟩ : Subgroup.closure S) ⟨b, hb⟩
    exact congrArg Subtype.val this
  · rw [Subgroup.relIndex, Subgroup.index]
    have : Finite t := ht.to_subtype
    have hmem : ∀ h : H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
        Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      intro h
      have e := norm_mul_unitary_matrix (1 : Matrix (Fin n) (Fin n) ℂ) _ (hU _ h.2)
      rw [Matrix.one_mul] at e
      rw [mem_closedBall_zero_iff, e]
    have hc : ∀ h : H, ∃ y ∈ t, dist ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) y < 1 / 4 := by
      intro h
      simpa [Metric.mem_ball] using Set.mem_iUnion₂.1 (hcov (hmem h))
    choose ctr hctr hdist using hc
    let f : H ⧸ (Subgroup.closure S).subgroupOf H → t := fun q => ⟨ctr q.out, hctr _⟩
    have hf : Function.Injective f := by
      intro q1 q2 hq
      have he : ctr q1.out = ctr q2.out := congrArg Subtype.val hq
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      apply Subgroup.subset_closure
      refine ⟨(q1.out⁻¹ * q2.out).2, ?_⟩
      have h1 := hdist q1.out
      have h2 := hdist q2.out
      rw [he] at h1
      rw [dist_eq_norm] at h1 h2
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [eq_inv_sub, norm_unitary_mul_matrix _ _ (hU _ (H.inv_mem q1.out.2))]
      calc ‖((q2.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - (q1.out : GL (Fin n) ℂ)‖
          ≤ ‖((q2.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - ctr q2.out‖ +
            ‖ctr q2.out - ((q1.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / 4 + 1 / 4 := by
            rw [norm_sub_rev (ctr q2.out)]
            exact add_lt_add h2 h1
        _ = 1 / 2 := by norm_num
    exact Nat.card_le_card_of_injective f hf

end

theorem jordan (n : ℕ) : ∃ J : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
    ∃ A : Subgroup (GL (Fin n) ℂ), A ≤ G ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      A.relIndex G ≤ J := by
  obtain ⟨J, hJ⟩ := jordan_unitary n
  refine ⟨J, fun G hG => ?_⟩
  obtain ⟨X, hX⟩ := exists_conj_mem_unitary_of_finite n G hG
  let f : GL (Fin n) ℂ →* GL (Fin n) ℂ := (MulAut.conj X).toMonoidHom
  have hfi : Function.Injective f := (MulAut.conj X).injective
  have hHfin : Finite (G.map f) := Finite.of_equiv G (G.equivMapOfInjective f hfi).toEquiv
  have hHU : ∀ h ∈ G.map f, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hX g hg
  obtain ⟨A', hA'H, hA'c, hA'i⟩ := hJ _ hHfin hHU
  refine ⟨A'.comap f, ?_, ?_, ?_⟩
  · exact (Subgroup.comap_mono hA'H).trans (Subgroup.comap_map_eq_self_of_injective hfi G).le
  · intro a ha b hb
    apply hfi
    rw [map_mul, map_mul]
    exact hA'c _ ha _ hb
  · rw [Subgroup.relIndex_comap]
    exact hA'i

end StrongApprox.Jordan
