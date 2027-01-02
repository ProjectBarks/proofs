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

public import HomologyGrowth.Shared.Defs
public import HomologyGrowth.ReductionTheory.Model

@[expose] public section

/-!
# Brown's criterion for a coarsely contractible space with stabilizers of finite type
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Shared

noncomputable section
open ReductionTheory

/-- A `Γ`-space with an invariant, locally finite bornology, finitely many orbits,
stabilizers of type `FP_∞` and a coarse contraction `cl` towards `o`. -/
structure CSpace (T : Theory) (Γ α : Type) [Group Γ] [MulAction Γ α] where
  near : ℕ → α → α → Prop
  o : α
  cl : ℕ → α → α
  mono : ∀ {r s : ℕ} {x y : α}, r ≤ s → near r x y → near s x y
  refl : ∀ x, near 0 x x
  symm : ∀ {r : ℕ} {x y : α}, near r x y → near r y x
  trans : ∀ {r s : ℕ} {x y z : α}, near r x y → near s y z → near (r + s) x z
  inv : ∀ {r : ℕ} (g : Γ) {x y : α}, near r x y → near r (g • x) (g • y)
  fin : ∀ r x, {y | near r x y}.Finite
  orb : ∃ R : Finset α, ∀ x : α, ∃ g : Γ, g • x ∈ R
  start : ∀ x, cl 0 x = o
  stop : ∀ x, ∃ t, ∀ t' ≥ t, cl t' x = x
  lip : ∀ r, ∃ s, ∀ t x y, near r x y → near s (cl t x) (cl t y)
  step : ∃ r, ∀ t x, near r (cl t x) (cl (t + 1) x)
  fp : ∀ x : α, T.FP (MulAction.stabilizer Γ x)

theorem fp_of_le' (T : Theory) {Γ : Type} [Group Γ] {H K : Subgroup Γ} (hle : H ≤ K)
    (hfi : H.relIndex K ≠ 0) (hK : T.FP K) : T.FP H :=
  T.fp_iso _ _ (Subgroup.subgroupOfEquivOfLe hle) (T.fp_sub _ _ ⟨hfi⟩ hK)

theorem fp_of_ge' (T : Theory) {Γ : Type} [Group Γ] {H K : Subgroup Γ} (hle : H ≤ K)
    (hfi : H.relIndex K ≠ 0) (hH : T.FP H) : T.FP K :=
  T.fp_over _ _ ⟨hfi⟩ (T.fp_iso _ _ (Subgroup.subgroupOfEquivOfLe hle).symm hH)

theorem fp_commens (T : Theory) {Γ : Type} [Group Γ] {H K : Subgroup Γ}
    (h : H.Commensurable K) (hK : T.FP K) : T.FP H :=
  fp_of_ge' T (inf_le_left : H ⊓ K ≤ H) (by rw [Subgroup.inf_relIndex_left]; exact h.2.relIndex_ne_zero)
    (fp_of_le' T inf_le_right (by rw [Subgroup.inf_relIndex_right]; exact h.1.relIndex_ne_zero) hK)

/-- A subgroup cut out inside `K` by finitely many conditions, each with finite `K`-orbit,
has finite index in `K`. -/
theorem relIndex_ne_zero_of_orbit {Γ β : Type} [Group Γ] [MulAction Γ β] {H K : Subgroup Γ}
    (b : β) (hfin : (MulAction.orbit K b).Finite) (hH : ∀ g ∈ K, g • b = b → g ∈ H) :
    H.relIndex K ≠ 0 := by
  have : Finite (MulAction.orbit K b) := hfin
  have : Finite (K ⧸ MulAction.stabilizer K b) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K b)
  have : (MulAction.stabilizer K b).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (H.subgroupOf K).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := MulAction.stabilizer K b) fun g hg => hH g g.2 hg
  exact Subgroup.FiniteIndex.index_ne_zero

/-- The kernel of a character inherits `FP_∞` when a central subgroup `C` meets it trivially
and its image is cotorsion. -/
theorem fp_ker' (T : Theory) (hT : RetrC T) {G : Type} [Group G] {A : Type} [CommGroup A] (hG : T.FP G) (χ : G →* A) (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * g = g * c) (hinj : ∀ c ∈ C, χ c = 1 → c = 1)
    (hpow : ∀ g, ∃ n ≠ 0, χ g ^ n ∈ C.map χ) : T.FP χ.ker := by
  have := hT.fg G hG
  have := ReductionTheory.finiteIndex_comap_of_pow χ (C.map χ) hpow
  let M := (C.map χ).comap χ
  have hM : T.FP M := T.fp_sub _ M inferInstance hG
  have hle : χ.ker ≤ M := fun k hk => by
    change χ k ∈ C.map χ; rw [MonoidHom.mem_ker.1 hk]; exact one_mem _
  have uniq : ∀ c ∈ C, ∀ c' ∈ C, χ c = χ c' → c = c' := fun c hc c' hc' e =>
    inv_mul_eq_one.1 (hinj _ (mul_mem (inv_mem hc) hc') (by simp [e]))
  have hex : ∀ g : M, ∃ c ∈ C, χ c = χ g := fun g => g.2
  choose s hsC hs using hex
  have hmem : ∀ g : M, (g : G) * (s g)⁻¹ ∈ χ.ker := fun g => by simp [hs]
  let r : M →* χ.ker :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_one' := Subtype.ext (by
        change (1 : G) * (s 1)⁻¹ = 1
        rw [hinj _ (hsC 1) (by rw [hs]; simp)]; simp)
      map_mul' := fun g h => Subtype.ext (by
        change (g : G) * h * (s (g * h))⁻¹ = g * (s g)⁻¹ * (h * (s h)⁻¹)
        rw [uniq _ (hsC (g * h)) _ (mul_mem (hsC g) (hsC h)) (by simp [hs]), mul_inv_rev,
          hC _ (inv_mem (hsC h)) (s g)⁻¹]
        simp only [mul_assoc]
        rw [
          ← mul_assoc (s g)⁻¹, hC _ (inv_mem (hsC g)) h, mul_assoc]) }
  refine hT.retract _ _ (Subgroup.inclusion hle) r (fun k => Subtype.ext ?_) hM
  change (k : G) * (s _)⁻¹ = k
  rw [hinj _ (hsC _) (by rw [hs]; exact k.2)]; simp

namespace CSpace

variable {T : Theory} {Γ α : Type} [Group Γ] [MulAction Γ α] (M : CSpace T Γ α)

def rips (r : ℕ) : Set (List α) := {l | ∀ x ∈ l, ∀ y ∈ l, M.near r x y}

theorem cocompact (i r : ℕ) : ∃ R : Finset (List α), ∀ l ∈ M.rips i, l.length = r →
    ∃ g : Γ, l.map (g • ·) ∈ R := by
  classical
  obtain ⟨R, hR⟩ := M.orb
  have hfin : (⋃ x ∈ R, {y | M.near i x y}).Finite :=
    R.finite_toSet.biUnion fun x _ => M.fin i x
  have := hfin.fintype
  refine ⟨Finset.univ.image fun v : Fin r → ⋃ x ∈ R, {y | M.near i x y} =>
    List.ofFn fun j => (v j).1, ?_⟩
  rintro l hl rfl
  rcases l with _ | ⟨a, l⟩
  · exact ⟨1, Finset.mem_image.2 ⟨Fin.elim0, Finset.mem_univ _, by simp⟩⟩
  · obtain ⟨g, hg⟩ := hR a
    refine ⟨g, Finset.mem_image.2 ⟨fun j => ⟨g • (a :: l).get j,
      Set.mem_biUnion hg (M.inv g (hl a (by simp) _ (List.get_mem _ _)))⟩, by simp, ?_⟩⟩
    apply List.ext_getElem <;> simp

theorem fp_stabL (i : ℕ) (l : List α) (hl : l ∈ M.rips i) (hne : l ≠ []) : T.FP (stabL Γ l) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have mem : ∀ g, g ∈ stabL Γ (a :: l) ↔ ∀ b ∈ a :: l, g • b = b := fun g => by
    simp [stabL, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  refine fp_of_le' T (K := MulAction.stabilizer Γ a) (fun g hg => (mem g).1 hg a (by simp))
    (relIndex_ne_zero_of_orbit (fun j : Fin l.length => l.get j) ?_ fun g hg e => ?_) (M.fp a)
  · have : Finite {y // M.near i a y} := M.fin i a
    refine (Set.finite_range fun v : Fin l.length → {y // M.near i a y} => fun j => (v j).1).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨fun j => ⟨(g : Γ) • l.get j, ?_⟩, rfl⟩
    have := M.inv (g : Γ) (hl a (by simp) _ (List.mem_cons_of_mem _ (List.get_mem l j)))
    rwa [MulAction.mem_stabilizer_iff.1 g.2] at this
  · refine (mem g).2 (List.forall_mem_cons.2 ⟨hg, fun b hb => ?_⟩)
    obtain ⟨j, rfl⟩ := List.get_of_mem hb
    exact congrFun e j

theorem stop_finset (s : Finset α) : ∃ t, ∀ t' ≥ t, ∀ g ∈ s, M.cl t' g = g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := M.stop a
    refine ⟨max t u, fun t' h g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hu t' (le_of_max_le_right h)
    · exact ht t' (le_of_max_le_left h) g hg

theorem kill (i r : ℕ) : ∃ j, ∀ z ∈ chains (M.rips i) r, bd α z = 0 →
    ∃ c ∈ chains (M.rips j) (r + 1), bd α c = z := by
  classical
  obtain ⟨s1, h1⟩ := M.lip i
  obtain ⟨s2, h2⟩ := M.step
  refine ⟨s2 + s1 + s2, fun z hz hz0 => ?_⟩
  have key : ∀ t x y, M.near i x y → ∀ p q,
      (p = M.cl t x ∨ p = M.cl (t + 1) x) → (q = M.cl t y ∨ q = M.cl (t + 1) y) →
      M.near (s2 + s1 + s2) p q := by
    intro t x y hxy p q hp hq
    have a : M.near s2 p (M.cl t x) := by
      rcases hp with rfl | rfl
      · exact M.mono (Nat.zero_le _) (M.refl _)
      · exact M.symm (h2 t x)
    have e : M.near s2 (M.cl t y) q := by
      rcases hq with rfl | rfl
      · exact M.mono (Nat.zero_le _) (M.refl _)
      · exact h2 t y
    exact M.trans (M.trans a (h1 t x y hxy)) e
  obtain ⟨N, hN⟩ := M.stop_finset (z.support.biUnion List.toFinset)
  have hfin : mp (M.cl N) z = z := by
    conv_rhs => rw [← mp_id z]
    simp only [mp, ex, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun l hl => ?_
    congr 2
    exact List.map_congr_left fun g hg =>
      hN N le_rfl g (Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 hg⟩)
  have hstart : mp (M.cl 0) z = mp (fun _ => M.o) z := by
    rw [show M.cl 0 = fun _ => M.o from funext M.start]
  refine ⟨cone M.o (mp (M.cl 0) z) +
    ∑ t ∈ Finset.range N, ex (prism (M.cl t) (M.cl (t + 1)) dl) z, add_mem ?_ ?_, ?_⟩
  · rw [hstart]
    refine ex_mem (ex_mem hz (S := chains {l | ∀ x ∈ l, x = M.o} r) fun l _ hl =>
      dl_mem (by simp) (by simpa using hl)) fun l hl e => dl_mem ?_ (by simp [e])
    have : ∀ x ∈ M.o :: l, x = M.o := List.forall_mem_cons.2 ⟨rfl, hl⟩
    intro x hx y hy
    rw [this x hx, this y hy]
    exact M.mono (Nat.zero_le _) (M.refl _)
  · refine Submodule.sum_mem _ fun t _ => ex_mem hz fun l hl e => prism_mem fun s hs e' =>
      dl_mem (fun p hp q hq => ?_) (e' ▸ e ▸ rfl)
    obtain ⟨x, hx, hp⟩ := hs p hp
    obtain ⟨y, hy, hq⟩ := hs q hq
    exact key t x y (hl x hx y hy) p q hp hq
  · rw [map_add, map_sum, bd_cone _ (by rw [bd_mp, hz0, map_zero]),
      Finset.sum_congr rfl fun t _ => bd_prism (M.cl t) (M.cl (t + 1)) hz0,
      Finset.sum_range_sub (fun t => mp (M.cl t) z), hfin]
    abel

include M in
theorem fp_group (hT : RetrC T) : T.FP Γ :=
  hT.filt Γ α M.rips (fun _ _ h _ hl x hx y hy => M.mono h (hl x hx y hy)) (by simp [rips])
    (fun i l hl k _ x hx y hy => hl x (List.mem_of_mem_eraseIdx hx) y (List.mem_of_mem_eraseIdx hy))
    (fun i g l hl x hx y hy => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      exact M.inv g (hl x hx' y hy'))
    M.cocompact M.fp_stabL M.kill

end CSpace

end

end Shared
