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
public import DegreeSixKernel.LatticeDecay.Ei.Inst
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Eichler's theorem in the centralizer of s and auxiliary primes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open Classical

variable {Z : Setup} {I : Invol Z} {v : Place}

theorem un1_rat {q : ℚ} (hq : q ≠ 0) (h : GQ v 0 q) (h' : GQ v 0 q⁻¹) : Un1 v q :=
  un1_of_sm hq ((gq_iff_sm (k := 0)).1 h) ((gq_iff_sm (k := 0)).1 h')

namespace Cen
variable {E : Cen I} {V : Finset Place} {k : ℕ}

theorem pre_tgt {x : Place → Z.D} (hx : Tgt I x) :
    (∀ v, E.pre (x v) ≠ 0) ∧ {v | E.pre (x v) ≠ 1}.Finite :=
  ⟨fun v ↦ E.pre_ne (hx.1 v), hx.2.subset fun v hv e ↦ hv (by rw [e, ← map_one E.ι, pre_ι])⟩

theorem nrd_pre {x : Z.D} (hx : UnC I x) : nrdQ x = Algebra.norm ℚ (E.N (E.pre x)) := by
  rw [← nrdQ_ι, E.ι_pre hx.1]

theorem norm_pi (t : ℤ) : QuadraticAlgebra.norm (⟨t, 1⟩ : K0 I) = ((t ^ 2 - I.r : ℤ) : ℚ) := by
  rw [QuadraticAlgebra.norm_def]; push_cast; ring

theorem κ_pi (t : ℤ) : E.κ (⟨t, 1⟩ : K0 I) = t + E.ω := by rw [κ_eq]; simp

theorem out_of_gd (h : E.Gd V v) : v ∉ V := let ⟨_, hw, e⟩ := h; e ▸ hw.2.2

namespace Base
variable (B : E.Base) (hB : B.S.V ⊆ V)
include hB

/-- `π` in `k0`. -/
def piK (E : Cen I) (π : Place → E.Fˣ) (p : Place) : K0 I :=
  if π p = E.πA p then ⟨E.tA p, 1⟩ else star ⟨E.tA p, 1⟩

theorem piK_spec {π : Place → E.Fˣ} (hg : E.Gd V v) (h : π v = E.πA v ∨ π v = E.σU (E.πA v)) :
    E.κ (piK E π v) = π v ∧ QuadraticAlgebra.norm (piK E π v) = ((E.tA v ^ 2 - I.r : ℤ) : ℚ) ∧
      Sm (modV {v}) 0 (π v : E.F) := by
  obtain ⟨-, -, ⟨g'⟩⟩ := B.tA_spec hB hg
  obtain ⟨g⟩ := B.genA hB hg
  have e : E.κ (⟨E.tA v, 1⟩ : K0 I) = E.πA v := by rw [κ_pi]; exact (val_toU g'.ne).symm
  unfold piK; split_ifs with h'
  · rw [h']; exact ⟨e, norm_pi _, g.sm⟩
  · rw [h.resolve_left h', ← cjF_κ, e, QuadraticAlgebra.norm_star]
    exact ⟨rfl, norm_pi _, E.sm_cjF g.sm⟩

theorem nonempty_eich (k : ℕ) : Nonempty (Eich I V k) := by
  obtain ⟨X, hσ, hG, hπ⟩ := B.exists_ext hB k
  have := X.finite
  obtain ⟨A, π, hA, htop⟩ := X.exists_aux
  have hA' : ∀ p ∈ A, E.Gd V p ∧ (π p = E.πA p ∨ π p = E.σU (E.πA p)) := by
    rw [← hG, ← hπ, ← hσ]; exact hA.2
  have hout : ∀ p ∈ A, p ∉ B.S.V := fun p hp h ↦ out_of_gd (hA' p hp).1 (hB h)
  have hspec := fun p hp ↦ B.piK_spec hB (hA' p hp).1 (hA' p hp).2
  have hcn : ∀ p ∈ A, (E.cg V k).cl p (toU (E.κ (piK E π p))) = (E.cg V k).cl p (π p) :=
    fun p hp ↦ by rw [(hspec p hp).1, toU_val]
  have hcn' : ∀ p ∈ A, (E.cg V k).cl p (toU (E.κ (star (piK E π p)))) =
      (E.cg V k).cl p (X.σ (π p)) := fun p hp ↦ by
    rw [← cjF_κ, (hspec p hp).1, ← val_σU, toU_val, hσ]
  refine ⟨{
    Cl := (E.cg V k).Cl
    fin := Fintype.ofFinite _
    cl := fun v x ↦ (E.cg V k).cl v (E.nu (E.pre x))
    cl_mul := fun v x y hx hy ↦ ?_
    cl_fin := fun x hx ↦ (CG.finprod_const (C := E.cg V k) fin_W (nu_mem (E.pre_ne hx))).1
    cl_glob := fun x hx ↦ (CG.finprod_const (C := E.cg V k) fin_W (nu_mem (E.pre_ne hx))).2
    cl_unit := fun v x hx ↦ ?_
    cn := fun v c ↦ (E.cg V k).cl v (toU (E.κ c))
    cl_nm := fun v f θ x₀ x₁ x₂ hf hθ he _ ↦ ?_
    lift := fun x hx h ↦ ?_
    Aux := A
    aux := fun p hp ↦ ?_
    cn_congr := fun p hp c u hc hu h1 h2 ↦ ?_
    π := piK E π
    gen := fun p hp ↦ ?_
    e := Nat.card (E.cg V k).Cl
    e_pos := Nat.card_pos
    solve := fun x y hx hy hc ↦ ?_ }⟩
  · obtain ⟨x, hx', rfl⟩ := E.exists_of_unC hx
    obtain ⟨y, hy', rfl⟩ := E.exists_of_unC hy
    rw [← map_mul, pre_ι, pre_ι, pre_ι, nu_mul hx' hy', CG.cl_mul (ok_nu hx') (ok_nu hy')]
  · obtain ⟨⟨hc, h0⟩, h⟩ := hx
    obtain ⟨x, -, rfl⟩ := E.exists_of_unC ⟨hc, h0⟩
    rw [pre_ι]; exact CG.cl_of_mem (InA.mem ⟨⟨h0, h.1, h.2.1⟩, h.2.2⟩)
  · obtain ⟨θ, rfl⟩ := E.surj θ hθ
    rw [← map_ev, map_eq_zero] at he
    simp only [← E.ι_κ]
    rw [show lin3 (E.ι θ) (E.ι (algebraMap E.F E.A (E.κ x₀))) (E.ι (algebraMap E.F E.A (E.κ x₁)))
      (E.ι (algebraMap E.F E.A (E.κ x₂))) = E.ι (lin3 θ (algebraMap E.F E.A (E.κ x₀))
      (algebraMap E.F E.A (E.κ x₁)) (algebraMap E.F E.A (E.κ x₂))) by simp [lin3], pre_ι, nu,
      E.N_lin3 hf he, show E.κ (nm3 f x₀ x₁ x₂) = _ from map_nm3' E.κ.toRingHom f x₀ x₁ x₂]
    rfl
  · obtain ⟨h1, h2⟩ := pre_tgt (E := E) hx
    obtain ⟨ξ, hξ, h⟩ := B.lift hB h1 h2 h
    refine ⟨E.ι ξ, E.unC hξ, fun v ↦ ?_⟩
    have := (h v).inU
    rwa [map_mul, map_inv₀, E.ι_pre (hx.1 v).1] at this
  · obtain ⟨h7, hr⟩ := B.big p (hout p hp)
    exact ⟨out_of_gd (hA' p hp).1, fun h ↦ hout p hp (B.ram p h), h7, prime_prime p, by omega, hr,
      _, (B.tA_spec hB (hA' p hp).1).1⟩
  · have hc' : E.κ c ≠ 0 := fun h ↦ hc (E.κ.injective (h.trans (map_zero _).symm))
    have hu' : E.κ u ≠ 0 := fun h ↦ hu (E.κ.injective (h.trans (map_zero _).symm))
    have hp' := out_of_gd (hA' p hp).1
    rw [← E.ιF_κ] at h1 h2
    rw [← map_inv₀] at h2
    have hW : Un1 p (E.κ u) := un1_of_sm hu' (E.sm_of_da (dm_one.2 h1)) (E.sm_of_da (dm_one.2 h2))
    rw [map_mul, toU_mul hu' hc']
    refine CG.cl_congr (fun h ↦ absurd h hp') ((mem_W_out hp').2 ?_)
    rwa [mul_div_cancel_right, val_toU]
  · obtain ⟨e1, e2, e3⟩ := hspec p hp
    obtain ⟨t1, t2, -⟩ := B.tA_spec hB (hA' p hp).1
    rw [← E.ιF_κ, ← E.ιF_κ, ← cjF_κ, e1, e2]
    exact ⟨B.int p (hout p hp) _ e3, B.int p (hout p hp) _ (E.sm_cjF e3),
      (gq_int_iff' _ 1).2 (by rwa [pow_one]), fun h ↦ t2 ((gq_int_iff' _ 2).1 h)⟩
  · obtain ⟨hx1, hx2⟩ := pre_tgt (E := E) hx
    obtain ⟨hy1, hy2⟩ := pre_tgt (E := E) hy
    let d : Place → E.Fˣ := (fun v ↦ E.nu (E.pre (x v))) / fun v ↦ E.nu (E.pre (y v))
    have hd : ∀ v, Algebra.norm ℚ (d v : E.F) = nrdQ (x v) / nrdQ (y v) := fun v ↦ by
      rw [nrd_pre (E := E) (hx.1 v), nrd_pre (E := E) (hy.1 v)]
      simp only [d, Pi.div_apply, Units.val_div_eq_div_val, val_nu (hx1 v), val_nu (hy1 v)]
      rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, Algebra.norm_inv]
    have h90 : ∀ v, ∃ f : E.Fˣ, (d v = 1 → f = 1) ∧
        (v ∉ V → d v / CG.quo E.σU f ∈ (E.cg V k).W v) := fun v ↦ by
      by_cases hv : v ∈ V ∨ d v = 1
      · refine ⟨1, fun _ ↦ rfl, fun hv' ↦ ?_⟩
        rw [hv.resolve_left hv', map_one, div_one]; exact one_mem _
      obtain ⟨f, hf, h⟩ := E.exists_h90_un1 (v := v) (d v).ne_zero (un1_rat (E.norm_ne (d v).ne_zero)
        (by rw [hd]; exact (hc v).2.1) (by rw [hd, inv_div]; exact (hc v).2.2))
      exact ⟨Units.mk0 f hf, fun e ↦ absurd (Or.inr e) hv, fun hv' ↦ (mem_W_out hv').2 (by
        rwa [Units.val_div_eq_div_val, val_quo])⟩
    choose f hf0 hf using h90
    have hfin : {v | v ∉ V ∧ f v ∉ (E.cg V k).W v}.Finite := (hx2.union hy2).subset fun v hv ↦ by
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      exact hv.2 (by rw [hf0 v (by simp [d, hn.1, hn.2])]; exact one_mem _)
    obtain ⟨f', hf', hff⟩ := CG.exists_off (C := E.cg V k) hfin
    obtain ⟨i, i', hi, e1, e2⟩ := X.solve hA htop (ad_nu hx1 hx2) (ad_nu hy1 hy2)
      (fun v hv ↦ Units.ext (by
        change ((d v * X.σ (d v) : E.Fˣ) : E.F) = 1
        rw [hσ, Units.val_mul, val_σU, ← norm_eq_aux, hd, (hc v).1 hv,
          div_self (by rw [nrd_pre (E := E) (hy.1 v)]; exact E.norm_ne (E.N_ne (hy1 v))),
          Rat.cast_one])) hf' fun v hv ↦ by
        rw [hσ]
        have := X.quo_W hv (hff v hv)
        rw [hσ, map_div] at this
        have := mul_mem (hf v hv) this
        rwa [div_mul_div_cancel] at this
    refine ⟨i, i', hi, ?_, ?_⟩
    · rw [Finset.prod_congr rfl fun p hp ↦ by rw [hcn p hp]]; exact e1
    · rw [Finset.prod_congr rfl fun p hp ↦ by rw [hcn p hp, hcn' p hp]]; exact e2

end Base
end Cen

/-- **Eichler's theorem** in the centralizer of `s`, with auxiliary primes. -/
theorem eichC : EichC := fun Z hO _ I ↦ by
  obtain ⟨E⟩ := nonempty_cen I
  obtain ⟨B⟩ := E.nonempty_base hO
  exact ⟨B.S.V, fun V hV k ↦ B.nonempty_eich hV k⟩

end

end LatticeDecay.Ei
end
