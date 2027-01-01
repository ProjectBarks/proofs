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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Tori.Dens
public import FunctionFieldKernel.Tori.Val
public import FunctionFieldKernel.Approx.Weak

/-! Almost strong approximation in a norm-one torus, in coordinates. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open ClassField Inputs.Quadratic Filter
open scoped Topology
open KernelCore (FFld Fq RatF Place Kv Frob LocSq)
open KernelCore.Algebra (emb)

noncomputable section

open Classical

variable {k : Type} [Field k] [FFld k] [RatF k] (G : Frob k)

/-- The radicands of `G`. -/
def fb (i : Fin G.r) : kˣ := iu (G.b i) (G.ne_zero i)

/-- The signs of `G`. -/
def fe (i : Fin G.r) : Prop := G.sq i = true

/-- The exponent. -/
def expo : ℕ := (2 ^ Fintype.card (Fin G.r)).factorial

theorem cons_fb (T : Finset (Fin G.r)) (h : (∏ j ∈ T, fb G j) ∈ pws 2 kˣ) :
    Even (T.filter fun j => ¬ fe G j).card := by
  have := G.consistent T (Or.inl (by
    rw [← coe_prod_iu T G.b G.ne_zero]; exact mem_pws_two.1 h))
  unfold fe; convert this; simp

theorem mem_places {v : Place k} (h : pl v ∈ Pat (fb G) (fe G)) : v ∈ G.places :=
  ⟨oddRes v, resSq_neg_one v, fun i =>
    have h' := notMem_iff.2 ⟨(fb G i).ne_zero, (h i).1⟩
    ⟨h', (resSq_iff h').trans (h i).2⟩⟩

theorem coe_prod_fb (T : Finset (Fin G.r)) :
    ((∏ j ∈ T, fb G j : kˣ) : k) = ((∏ j ∈ T, G.b j : KernelCore.OInt k) : k) :=
  coe_prod_iu T G.b G.ne_zero

/-- Places at which the nonsquare products of the radicands are nonsquares. -/
theorem exists_detect (A : Finset (Place k)) :
    ∃ V0 : Finset (Place k), (∀ v ∈ V0, v ∉ A) ∧
      ∀ d : kˣ, ¬ IsSquare (d : k) → (∀ v ∈ V0, d ∈ lsq (pl v)) →
        ∀ T : Finset (Fin G.r), d * ∏ j ∈ T, fb G j ∉ pws 2 kˣ := by
  have key : ∀ T : Finset (Fin G.r), ∃ W : Finset (Place k), (∀ v ∈ W, v ∉ A) ∧
      ((∀ v ∈ W, (∏ j ∈ T, fb G j) ∈ lsq (pl v)) → (∏ j ∈ T, fb G j) ∈ pws 2 kˣ) := fun T => by
    by_cases h : (∏ j ∈ T, fb G j) ∈ pws 2 kˣ
    · exact ⟨∅, by simp, fun _ => h⟩
    · have h' : ¬ IsSquare ((∏ j ∈ T, G.b j : KernelCore.OInt k) : k) := fun h' =>
        h (mem_pws_two.2 (by rwa [coe_prod_fb]))
      obtain ⟨v, ⟨-, hv, hn⟩, hA⟩ := ((manyNonsq _ h').sdiff A.finite_toSet).nonempty
      refine ⟨{v}, by simpa using hA, fun hs => absurd ?_ hn⟩
      rw [resSq_iff hv, show ju _ hv = ∏ j ∈ T, fb G j from Units.ext (coe_prod_fb G T).symm]
      exact hs v (Finset.mem_singleton_self v)
  choose W hW hW' using key
  refine ⟨Finset.univ.biUnion W, fun v hv => ?_, fun d hdn hd T hT => ?_⟩
  · obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.1 hv
    exact hW T v hT
  have h1 := hW' T fun v hv => (Subgroup.mul_mem_cancel_left _
    (hd v (Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _, hv⟩))).1 (pws_le_lpow hT)
  exact hdn (mem_pws_two.1 ((Subgroup.mul_mem_cancel_right _ h1).1 hT))

theorem dist_lt_of {E : Type} [NormedField E] {p q : E × E} {ε : ℝ} (h1 : ‖p.1 - q.1‖ ≤ ε / 2)
    (h2 : ‖p.2 - q.2‖ ≤ ε / 2) (hε : 0 < ε) : dist p q < ε := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_lt (by linarith) (by linarith)

theorem norm_le_of_deep {v : Place k} {x : k} (h : Deep (pl v) 0 x) : ‖emb v x‖ ≤ 1 :=
  (KernelCore.Algebra.norm_emb_le_iff v x).2 (deep_zero_iff.1 h)

variable {G} {d : kˣ} [Fact (¬ IsSquare (d : k))]

/-- Elements small above `v` have small coordinates. -/
theorem exists_small_coords (v : Place k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ γ : QE (d : k), DeepAb (pl v) m γ → ‖emb v γ.re‖ ≤ ε ∧ ‖emb v γ.im‖ ≤ ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (KernelCore.Algebra.norm_pi_lt v)
  have key : ∀ x : k, Deep (pl v) j x → ‖emb v x‖ ≤ ε := fun x hx =>
    (KernelCore.Algebra.norm_le_pi_pow_iff.2 (by rwa [KernelCore.Algebra.val_emb])).trans hj.le
  set c := ((pl v).ord d).natAbs
  refine ⟨2 * (j + c), fun γ hγ => ?_⟩
  have hγ' : DeepAb (pl v) (2 * ((j + c : ℕ) : ℤ)) γ := fun w hw => by exact_mod_cast hγ w hw
  exact ⟨key _ (hγ'.re.mono (by omega)), key _ (hγ'.im.mono (by omega))⟩

/-- The core approximation statement. -/
theorem core (hind : ∀ T : Finset (Fin G.r), d * ∏ j ∈ T, fb G j ∉ pws 2 kˣ)
    (A V : Finset (Place k)) (hV : ∀ v ∉ V, (pl v).ord d = 0)
    (τ : ∀ v : Place k, QA (emb v d)) (hτ : ∀ v ∈ V, (τ v).norm = 1)
    (U : ∀ v : Place k, Set (Kv v × Kv v)) (hU : ∀ v ∈ V, U v ∈ 𝓝 (1, 0)) :
    ∃ z : QA (d : k), z.norm = 1 ∧
      (∀ v ∈ V, pr (star (τ v ^ (2 * expo G)) * bc (emb v) d z) ∈ U v) ∧
      ∀ v ∉ V, v ∉ G.places \ (A : Set (Place k)) → ‖emb v z.re‖ ≤ 1 ∧ ‖emb v z.im‖ ≤ 1 := by
  -- radii
  have hrad : ∀ v, ∃ δ > (0 : ℝ), v ∈ V → ∀ x u : QA (emb v d), dist (pr x) (pr (τ v)) < δ →
      dist (pr u) (1, 0) < δ → x.norm ≠ 0 ∧ pr (err (τ v) (expo G) x u) ∈ U v := fun v => by
    by_cases hv : v ∈ V
    · obtain ⟨δ, hδ, h⟩ := exists_err_near (hτ v hv) (expo G) (hU v hv)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hv⟩
  choose δ hδ hδ' using hrad
  obtain ⟨δ0, hδ0, hle⟩ := KernelCore.Approx.exists_pos_le V (fun v => δ v / 2) fun v _ => half_pos (hδ v)
  obtain ⟨x1, hx1⟩ := KernelCore.Approx.weak_k V (fun v => (τ v).re) hδ0
  obtain ⟨x2, hx2⟩ := KernelCore.Approx.weak_k V (fun v => (τ v).im) hδ0
  -- a nonzero global approximant
  obtain ⟨α, hα⟩ : ∃ α : (QE (d : k))ˣ, ∀ v ∈ V,
      dist (pr (bc (emb v) d α)) (pr (τ v)) < δ v := by
    have hnear : ∀ v ∈ V, dist (pr (bc (emb v) d (qe (d : k) x1 x2))) (pr (τ v)) < δ v := fun v hv =>
      dist_lt_of ((hx1 v hv).trans (hle v hv)) ((hx2 v hv).trans (hle v hv)) (hδ v)
    by_cases h0 : qe (d : k) x1 x2 = 0
    · refine ⟨1, fun v hv => absurd ?_ ((hδ' v hv _ 1 (hnear v hv)
        (by change dist ((1 : Kv v), (0 : Kv v)) _ < _; rw [dist_self]; exact hδ v)).1)⟩
      rw [h0, map_zero, QuadraticAlgebra.norm_zero]
    · exact ⟨Units.mk0 _ h0, hnear⟩
  -- depth
  have hdep : ∀ v, ∃ m : ℕ, ∀ γ : QE (d : k), DeepAb (pl v) m γ →
      ‖emb v γ.re‖ ≤ δ v / 2 ∧ ‖emb v γ.im‖ ≤ δ v / 2 := fun v =>
    exists_small_coords v (half_pos (hδ v))
  choose m hm using hdep
  set S : Finset (PK k) := insert (pinf k) (V.image pl) with hS
  set B : Finset (PK k) := insert (pinf k) ((A ∪ V).image pl) with hB
  have hSB : S ⊆ B := Finset.insert_subset_insert _
    (Finset.image_subset_image Finset.subset_union_right)
  obtain ⟨β, hβ, hβ'⟩ := exists_approxW (T := up (QE (d : k)) S) (e := V.sup m) (N := expo G)
    (by positivity) ⟨abv _ (pinf k), mem_up.2 (by rw [dn_abv]; exact Finset.mem_insert_self _ _)⟩
    (dense_above (fb G) (fe G) (cons_fb G) d hind B)
    (fun w hw h => hw.2 (hSB (mem_up.1 h)))
    (fun i hi hi' => Nat.dvd_factorial hi hi') α
  refine ⟨qq (β : QE (d : k)), norm_qq (norm_ne_zero' β), fun v hv => ?_, fun v hv hv' => ?_⟩
  · set u := β / α ^ expo G
    have hu := hm v ((u : QE (d : k)) - 1) fun w hw =>
      (mem_cong.1 hβ w (mem_up.2 (hw ▸ Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hv)))).mono
        (by exact_mod_cast (Finset.le_sup (f := m) hv).trans (le_max_left _ _))
    have e : (β : QE (d : k)) = (α : QE (d : k)) ^ expo G * u := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_div_cancel]
    have hnear : dist (pr (bc (emb v) d u)) (1, 0) < δ v := by
      refine dist_lt_of ?_ ?_ (hδ v)
      · change ‖emb v (u : QE (d : k)).re - 1‖ ≤ _
        simpa [QuadraticAlgebra.re_one] using hu.1
      · change ‖emb v (u : QE (d : k)).im - 0‖ ≤ _
        simpa [QuadraticAlgebra.im_one] using hu.2
    have := (hδ' v hv _ _ (hα v hv) hnear).2
    rw [e, bc_qq, map_mul, map_pow]
    exact this
  · have hvS : pl v ∉ S := fun h => (Finset.mem_insert.1 h).elim (pl_ne_pinf v) fun h => by
      obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
      exact hv (pl_inj e ▸ hw)
    have hunit : ∀ w : Pl (Fq k) (QE (d : k)), dn k w = pl v → w.ord β = 0 := fun w hw =>
      hβ' w (by rwa [mem_up, hw]) fun h => by
        obtain ⟨h1, h2⟩ := h
        rw [hw] at h1 h2
        exact hv' ⟨mem_places G h1, fun hA => h2 (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hA)))⟩
    have hI : DeepAb (pl v) (2 * ((0 : ℕ) : ℤ)) (qq (β : QE (d : k))) := fun w hw => by
      simpa using ord_qq β (w := w) fun w' hw' => hunit w' (hw'.trans hw)
    refine ⟨norm_le_of_deep hI.re, norm_le_of_deep ?_⟩
    simpa [hV v hv] using hI.im

end

end Tori
