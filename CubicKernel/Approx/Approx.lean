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

public import CubicKernel.Base
public import CubicKernel.Approx.Open

@[expose] public section

/-! # Strong approximation for SL₁ of a cubic division algebra -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Deepening by powers -/

/-- Some positive power of an element integral at `v` is deep. -/
theorem exists_pow_FG {g : Z.G} (hg : g ∈ FG Z v 0) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ FG Z v n := by
  obtain ⟨T, hT⟩ := exists_index (Z := Z) (v := v) n
  choose c hc hc' using fun i : ℕ ↦ hT (Z.toLoc v (g ^ i)) (pow_mem hg i)
  obtain ⟨i, j, hij, e⟩ := exists_lt_eq fun i ↦ (⟨c i, hc i⟩ : T)
  have e' : c i = c j := congrArg Subtype.val e
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨m + 1, m.succ_pos, ?_⟩
  have h1 := hc' i
  rw [e'] at h1
  have := mul_mem (inv_mem h1) (hc' (i + m + 1))
  rw [show i + m + 1 = i + (m + 1) by ring, pow_add, map_mul] at this
  change Z.toLoc v (g ^ (m + 1)) ∈ Ksub Z v n
  convert this using 1; group

theorem exists_pow_FG_all {g : Z.G} (hg : ∀ v, g ∈ FG Z v 0) (V : Finset Place) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ v ∈ V, g ^ m ∈ FG Z v n := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert v V _ ih =>
    obtain ⟨m, hm, h⟩ := ih
    obtain ⟨m', hm', h'⟩ := exists_pow_FG (v := v) (pow_mem (hg v) m) n
    refine ⟨m * m', Nat.mul_pos hm hm', fun w hw ↦ ?_⟩
    rw [pow_mul]
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact h'
    · exact pow_mem (h w hw) _

/-- An element of infinite order in `O¹`, deep on `V`. -/
theorem exists_seed (V : Finset Place) (n : ℕ) :
    ∃ g : Z.G, (∀ v, g ∈ FG Z v 0) ∧ (∀ v ∈ V, g ∈ FG Z v n) ∧ ∀ m : ℕ, 0 < m → g ^ m ≠ 1 := by
  obtain ⟨g, hg, hinf⟩ := exists_infOrd (Z := Z)
  have hg0 : ∀ v, g ∈ FG Z v 0 := fun v ↦ mem_Ksub0_toLoc.2 (at_of_mem hg)
  obtain ⟨m, hm, h⟩ := exists_pow_FG_all hg0 V n
  exact ⟨g ^ m, fun v ↦ pow_mem (hg0 v) m, h, fun m' hm' ↦ by
    rw [← pow_mul]; exact hinf _ (Nat.mul_pos hm hm')⟩

/-- A power prime to `p` keeps the exact depth. -/
theorem not_gd_pow {r u : ℕ} (hr : 1 ≤ r) {g : Z.G} (hg : g ∈ FG Z v r)
    (hg' : ¬ GD v (r + 1) (vec g)) (hu : ¬ v.prime ∣ u) : ¬ GD v (r + 1) (vec (g ^ u)) := by
  intro h
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have h1 := h.sub ((gd_vec_pow hg u).mono (m := r + 1) (by omega))
  rw [sub_sub_cancel] at h1
  refine hg' fun i ↦ ?_
  have h2 := h1 i
  rw [co_loc, map_smul, Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast] at h2
  have h3 := valued_natCast (v := v) hu0
  rw [Nat.factorization_eq_zero_of_not_dvd hu] at h3
  have := (vdeep_mul_of_eq (n := r + 1) h3).1 (by simpa using h2)
  rwa [co_loc]

/-- A power divisible by `p ^ t` deepens by `t`. -/
theorem pow_mem_FG_of_dvd {r t u : ℕ} (hr : 2 ≤ r) {g : Z.G} (hg : g ∈ FG Z v r)
    (hu : v.prime ^ t ∣ u) : g ^ u ∈ FG Z v (r + t) := by
  obtain ⟨m, rfl⟩ := hu
  rw [pow_mul]; exact pow_mem (gd_vec_pow_pow hr hg t).1 m

/-! ## Openness -/

/-- The family preserves `Γ_V`. -/
def CjFam.Good (Φ : CjFam Z) (V : Finset Place) : Prop :=
  ∀ v ∉ V, ∀ i, At v (Φ.c i) ∧ At v (Φ.c i)⁻¹

theorem CjFam.exists_good (Φ : CjFam Z) (V : Finset Place) : ∃ W, V ⊆ W ∧ Φ.Good W := by
  classical
  have hfin : (⋃ i, {v : Place | ¬ Dp v 0 (Z.loc v (Φ.c i))} ∪
      {v : Place | ¬ Dp v 0 (Z.loc v (Φ.c i)⁻¹)}).Finite :=
    Set.finite_iUnion fun i ↦ (finite_not_dp _).union (finite_not_dp _)
  refine ⟨V ∪ hfin.toFinset, Finset.subset_union_left, fun v hv i ↦ ?_⟩
  have : ¬ (¬ Dp v 0 (Z.loc v (Φ.c i)) ∨ ¬ Dp v 0 (Z.loc v (Φ.c i)⁻¹)) := fun h ↦
    hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, h⟩)))
  push Not at this
  exact this

theorem CjFam.Good.mem {Φ : CjFam Z} {V : Finset Place} (hV : Φ.Good V) {g : Z.G}
    (hg : g ∈ (sys Z).ΓV V) (i : Fin Φ.N) : cjG (Φ.hc i) g ∈ (sys Z).ΓV V := fun v hv ↦
  mem_Ksub0_toLoc.2 (((hV v hv i).1.mul (mem_Ksub0_toLoc.1 (hg v hv))).mul (hV v hv i).2)

/-- Approximation at one place of `V`, deep at the others. -/
theorem CjFam.exists_one (Φ : CjFam Z) {V : Finset Place} (hV : Φ.Good V) {v : Place}
    (hv : v ∈ V) : ∃ A : ℕ, ∀ h ∈ FG Z v A, ∀ e : ℕ, ∃ x ∈ (sys Z).ΓV V,
      h⁻¹ * x ∈ FG Z v e ∧ ∀ w ∈ V, w ≠ v → x ∈ FG Z w e := by
  classical
  obtain ⟨r₀, hfill⟩ := Φ.exists_fill v
  obtain ⟨g, hg0, hg, hinf⟩ := exists_seed (Z := Z) V (r₀ + 2)
  have hne : ∀ m : ℕ, 0 < m → vec (g ^ m) ≠ 0 := fun m hm e ↦
    hinf m hm (Subtype.ext (Units.ext (sub_eq_zero.1 e)))
  obtain ⟨r, hr, hgr, hgr'⟩ := exists_exact (mem_FG.1 (hg v hv)) (by simpa using hne 1 one_pos)
  replace hgr := mem_FG.2 hgr
  obtain ⟨A, hA⟩ := hfill r (by omega)
  choose κ hκ using Φ.exists_bd (Z := Z)
  refine ⟨A, fun h hh e ↦ ?_⟩
  let W := V.erase v
  let t := e + V.sup κ
  let u := modV W ^ t
  have hu : ¬ v.prime ∣ u := not_dvd_modV_pow (Finset.notMem_erase v V) t
  let H : Subgroup Z.G := (sys Z).ΓV V ⊓ ⨅ w ∈ W, FG Z w e
  have hH : ∀ x, x ∈ H ↔ x ∈ (sys Z).ΓV V ∧ ∀ w ∈ W, x ∈ FG Z w e := fun x ↦ by
    simp [H, Subgroup.mem_iInf]
  have hgu : g ^ u ∈ FG Z v r := pow_mem hgr u
  obtain ⟨x, hx, hxh⟩ := hA H (g ^ u) hgu (not_gd_pow (by omega) hgr hgr' hu)
    (fun j i ↦ (hH _).2 ⟨hV.mem (pow_mem (pow_mem (fun w _ ↦ hg0 w) u) j) i, fun w hw ↦ by
      have hwV := Finset.mem_of_mem_erase hw
      have h1 := pow_mem_FG_of_dvd (t := t) (by omega) (hg w hwV)
        (pow_dvd_pow_of_dvd (dvd_modV.2 hw) t)
      have h2 := Finset.le_sup (f := κ) hwV
      exact hκ w e _ (FG_anti (by omega) (pow_mem h1 j)) i⟩) h hh e
  obtain ⟨hx1, hx2⟩ := (hH x).1 hx
  exact ⟨x, hx1, by simpa using inv_mem hxh,
    fun w hw hne ↦ hx2 w (Finset.mem_erase.2 ⟨hne, hw⟩)⟩

/-- **Openness** of the closure of `Γ_V`. -/
theorem CjFam.openG (Φ : CjFam Z) {V : Finset Place} (hV : Φ.Good V) : (sys Z).OpenG V := by
  classical
  obtain ⟨A, hA⟩ := exists_common V (fun v A ↦ ∀ h ∈ FG Z v A, ∀ e : ℕ, ∃ x ∈ (sys Z).ΓV V,
      h⁻¹ * x ∈ FG Z v e ∧ ∀ w ∈ V, w ≠ v → x ∈ FG Z w e)
    (fun v _ _ hab h x hx ↦ h x (FG_anti hab hx)) fun v hv ↦ Φ.exists_one hV hv
  refine ⟨A, fun g hg e ↦ ?_⟩
  have hg : ∀ v ∈ V, g ∈ FG Z v A := hg
  have key : ∀ W : Finset Place, W ⊆ V → ∃ x ∈ (sys Z).ΓV V,
      (∀ w ∈ W, g⁻¹ * x ∈ FG Z w e) ∧ ∀ w ∈ V, w ∉ W → x ∈ FG Z w (max e A) := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, one_mem _, by simp, fun w _ _ ↦ one_mem _⟩
    | insert v W hvW ih =>
      intro hsub
      have hv : v ∈ V := hsub (Finset.mem_insert_self v W)
      obtain ⟨x, hx, hx1, hx2⟩ := ih ((Finset.subset_insert v W).trans hsub)
      obtain ⟨y, hy, hy1, hy2⟩ := hA v hv (x⁻¹ * g)
        (mul_mem (inv_mem (FG_anti (le_max_right e A) (hx2 v hv hvW))) (hg v hv)) (max e A)
      refine ⟨x * y, mul_mem hx hy, fun w hw ↦ ?_, fun w hw hw' ↦ ?_⟩
      · rw [← mul_assoc]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · simpa [mul_assoc] using FG_anti (le_max_left e A) hy1
        · exact mul_mem (hx1 w hw) (FG_anti (le_max_left e A) (hy2 w
            (hsub (Finset.mem_insert_of_mem hw)) (ne_of_mem_of_not_mem hw hvW)))
      · rw [Finset.mem_insert, not_or] at hw'
        exact mul_mem (hx2 w hw hw'.2) (hy2 w hw hw'.1)
  obtain ⟨x, hx, h, -⟩ := key V subset_rfl
  refine ⟨x, hx, fun v hv ↦ ?_⟩
  have : Z.toLoc v (g⁻¹ * x) ∈ Ksub Z v e := h v hv
  rwa [map_mul, map_inv] at this

/-! ## Strong approximation -/

theorem eq_top_of_not_ram (hv : ¬ Z.Ram v) (H : Subgroup (Z.Gv v)) (hH : H.FiniteIndex) :
    H = ⊤ := by
  obtain ⟨ψ⟩ := not_isEmpty_iff.1 hv
  let f : SL3 (Kv v) →* Z.Gv v := (modelEquiv ψ).symm.toMonoidHom
  have := CubicKernel.Layers.eq_top_of_finiteIndex (H.comap f)
  refine eq_top_iff.2 fun g _ ↦ ?_
  simpa [f] using (this ▸ Subgroup.mem_top (modelEquiv ψ g) : modelEquiv ψ g ∈ H.comap f)

theorem strong : (sys Z).Strong := by
  obtain ⟨Φ⟩ := nonempty_cjFam (Z := Z)
  exact Sys.strong_of_global (fun v n ↦ exists_index n) weak
    (fun V x ↦ let ⟨a, ha⟩ := weak V x 0; ⟨a, trivial, ha⟩)
    (fun V ↦ let ⟨W, hW, hG⟩ := Φ.exists_good V; ⟨W, hW, Φ.openG hG, finG W⟩)
    (finite_ram' (Z := Z)).toFinset fun v hv ↦
      eq_top_of_not_ram fun h ↦ hv ((Set.Finite.mem_toFinset _).2 h)

/-- **Strong approximation** for `SL₁(D)`. -/
theorem approx : CubicKernel.Core.Contract.Approx := fun Z _ T g n _ ↦ by
  obtain ⟨x, hx, hx'⟩ := strong (Z := Z) T g (T.sup fun v ↦ n.factorization v.prime)
  exact ⟨x, fun v hv ↦ inK_iff.2 (Ksub_anti (Finset.le_sup (f := fun v : Place ↦ n.factorization v.prime) hv) (hx v hv)),
    fun v hv ↦ inK_iff.2 (hx' v hv)⟩

end

end CubicKernel.Arith
