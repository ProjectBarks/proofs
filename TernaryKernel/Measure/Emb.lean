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

public import TernaryKernel.Witness.Orders
public import TernaryKernel.Measure.Cls
public import TernaryKernel.Measure.Amb
public import TernaryKernel.Measure.Lat
public import TernaryKernel.Measure.Norm

/-! # The embedding of `Γ` in `SL₃(ℚ_p)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel
open scoped Matrix

noncomputable section

variable {Z : Setup}

theorem mem_kball {v : Place} {i : ℤ} {x : Kv v} : x ∈ (Dc.loc v).ball i ↔ VDeep v (-i) x := by
  have := vdeep_zpow_mul (v := v) (m := i) (n := -i) (x := x)
  rw [add_neg_cancel, vdeep_zero_iff] at this
  exact this

variable (Z)

/-- A square root of `-δ` in `ℚ_p`. -/
def rt : Kv Z.p := Z.splits.choose

theorem rt_sq : rt Z * rt Z = -(Z.δ : Kv Z.p) := Z.splits.choose_spec

theorem rt_ne : rt Z ≠ 0 := fun h ↦ by
  have := rt_sq Z
  rw [h, mul_zero, eq_comm, neg_eq_zero] at this
  exact Nat.cast_ne_zero.2 Z.pos.1.ne' this

theorem b₁_ne : (Z.b₁ : Kv Z.p) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.1.ne'
theorem b₂_ne : (Z.b₂ : Kv Z.p) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.2.ne'

theorem vdeep_rt : VDeep Z.p 0 (rt Z) := by
  rw [vdeep_zero_iff]
  by_contra h
  rw [not_le] at h
  have h1 : VDeep Z.p 0 (rt Z * rt Z) := by rw [rt_sq]; exact VDeep.neg (vdeep_natCast _)
  rw [vdeep_zero_iff, map_mul] at h1
  exact (one_lt_mul_of_lt_of_le h h.le).not_ge h1

/-- The first component `K_p → ℚ_p`. -/
abbrev ev1 : Z.Kloc Z.p →+* Kv Z.p := evH (rt Z) (rt_sq Z)

/-- The second component `K_p → ℚ_p`. -/
abbrev ev2 : Z.Kloc Z.p →+* Kv Z.p := evH (-rt Z) (sq_neg' (rt_sq Z))

/-- `G(ℚ_p) ≃ SL₃(ℚ_p)`. -/
def spl : Z.Gloc Z.p ≃* Sh.Gv Z.p := splitEquiv (rt_sq Z) (rt_ne Z) (b₁_ne Z) (b₂_ne Z)

/-- `Γ → SL₃(ℚ_p)`. -/
def emb : Z.Gamma →* Sh.Gv Z.p := (spl Z).toMonoidHom.comp ((toP Z).comp Z.Gam.subtype)

variable {Z}

theorem spl_apply (g : Z.Gloc Z.p) (i j : Fin 3) : Dc.mat (spl Z g) i j = ev1 Z (mat g i j) := rfl

theorem emb_apply (g : Z.Gamma) (i j : Fin 3) :
    Dc.mat (emb Z g) i j = ev1 Z (Z.loc Z.p (Z.elt g i j)) := rfl

theorem vdeep_ev1 {n : ℤ} {x : Z.Kloc Z.p} (h : QDp n x) : VDeep Z.p n (ev1 Z x) :=
  VDeep.add h.1 (VDeep.mul0' h.2 (vdeep_rt Z))

theorem vdeep_ev2 {n : ℤ} {x : Z.Kloc Z.p} (h : QDp n x) : VDeep Z.p n (ev2 Z x) :=
  VDeep.add h.1 (VDeep.mul0' h.2 (VDeep.neg (vdeep_rt Z)))

theorem mb_spl {k : ℕ} {g : Z.Gloc Z.p} (h : LDp (-k) (mat g)) :
    Sh.MB (Dc.loc Z.p) k (Dc.mat (spl Z g)) := fun i j ↦ mem_kball.2 (vdeep_ev1 (h i j))

theorem mdp_spl {k : ℕ} {g : Z.Gloc Z.p} (h : Sh.MB (Dc.loc Z.p) k (Dc.mat (spl Z g))) :
    MDp Z.p (-k) ((mat g).map (ev1 Z)) := fun i j ↦ mem_kball.1 (h i j)

variable (Z) in
/-- Bounded elements of `SL₃(ℚ_p)` are bounded in `G(ℚ_p)`. -/
theorem exists_ldp_of_bd : ∃ c : ℕ, ∀ (k : ℕ) (g : Z.Gloc Z.p), Sh.Bd (Dc.loc Z.p) k (spl Z g) →
    LDp (-(k + c : ℕ)) (mat g) := by
  obtain ⟨c, hc⟩ := exists_vdeep_all (v := Z.p) fun t : Fin 4 × Fin 4 ↦
    if h : t.1.1 < 3 ∧ t.2.1 < 3 then (gramInv Z.b₁ Z.b₂ : M3 (Kv Z.p)) ⟨t.1, h.1⟩ ⟨t.2, h.2⟩
    else if t.1 = 3 then (2 : Kv Z.p)⁻¹ else (2 * rt Z)⁻¹
  have hJ : MDp Z.p (-c) (gramInv Z.b₁ Z.b₂) := fun i j ↦ by
    simpa [i.2, j.2] using hc (i.castSucc, j.castSucc)
  have h2 : VDeep Z.p (-c) (2 : Kv Z.p)⁻¹ := by simpa using hc (3, 3)
  have h3 : VDeep Z.p (-c) (2 * rt Z)⁻¹ := by simpa using hc (0, 3)
  refine ⟨c + c, fun k g hg ↦ ?_⟩
  have a := mdp_spl hg.1
  have a' : MDp Z.p (-k) ((mat g).map (ev1 Z)).adjugate := by
    have := hg.2; rw [← map_inv] at this
    have := mdp_spl this
    rwa [mat_inv, map_adj] at this
  have b : MDp Z.p (-c + -k) ((mat g).map (ev2 Z)) := by
    rw [snd_eq_dualM (rt_sq Z) (b₁_ne Z) (b₂_ne Z)]
    exact (hJ.mul a'.transpose).mul0' (mdp_diag vdeep_one (vdeep_natCast _) (vdeep_natCast _))
  intro i j
  have a1 : VDeep Z.p (-c + -k) (ev1 Z (mat g i j)) := VDeep.mono (a i j) (by omega)
  have b1 : VDeep Z.p (-c + -k) (ev2 Z (mat g i j)) := b i j
  constructor
  · rw [re_eq_evH (rt_sq Z), div_eq_mul_inv]
    exact VDeep.mono (VDeep.mul (VDeep.add a1 b1) h2) (by push_cast; omega)
  · rw [im_eq_evH (rt_sq Z) (rt_ne Z), div_eq_mul_inv]
    exact VDeep.mono (VDeep.mul (VDeep.sub a1 b1) h3) (by push_cast; omega)

variable (Z) in
/-- `Γ` as a cocompact lattice in `SL₃(ℚ_p)`. -/
theorem exists_lat : ∃ Λ : Sh.Lat (Sh.Gv Z.p) Z.Gamma, Λ.ι = emb Z := by
  obtain ⟨c, hc⟩ := exists_ldp_of_bd Z
  obtain ⟨k, hk⟩ := exists_cocompact Z
  obtain ⟨r, hr⟩ := Sh.exists_ball_of_bd (v := Z.p) (k + k)
  refine ⟨⟨emb Z, fun s ↦ ?_, r, fun x ↦ ?_⟩, rfl⟩
  · obtain ⟨l, hl⟩ := Sh.exists_bd_of_sz (v := Z.p) s
    exact (finite_gam (l + c)).subset fun γ hγ ↦ hc l _ (hl _ hγ)
  · obtain ⟨γ, hγ⟩ := hk ((spl Z).symm x)
    refine ⟨γ, hr _ (Sh.bd_of_MB ?_)⟩
    have := mb_spl hγ
    rwa [map_mul, MulEquiv.apply_symm_apply] at this

/-- Elements of `H(ℚ_p)`. -/
theorem inH_of_hp {g : Z.Gloc Z.p} (h : spl Z g ∈ Sh.Hp (Kv Z.p)) : InH (mat g) := by
  have h' := inv_mem h
  rw [← map_inv] at h'
  obtain ⟨e0, e1, e2⟩ := (inSU_mat g).2.inv_row (mat_mul_inv g)
  have r0 : ev1 Z (mat g⁻¹ 0 0) = 1 := (h' 0).2
  have r1 : ev1 Z (mat g⁻¹ 0 1) = 0 := (h' 1).2
  have r2 : ev1 Z (mat g⁻¹ 0 2) = 0 := (h' 2).2
  have c0 : ev1 Z (mat g 0 0) = 1 := (h 0).1
  have c1 : ev1 Z (mat g 1 0) = 0 := (h 1).1
  have c2 : ev1 Z (mat g 2 0) = 0 := (h 2).1
  change _ = cjQ _ at e0
  change _ = (Z.b₁ : Z.Kloc Z.p) * cjQ _ at e1
  change _ = (Z.b₂ : Z.Kloc Z.p) * cjQ _ at e2
  rw [e0, evH_cj] at r0
  rw [e1, map_mul, map_natCast, evH_cj] at r1
  rw [e2, map_mul, map_natCast, evH_cj] at r2
  exact ⟨ext_evH (rt_sq Z) (rt_ne Z) (by rw [c0, map_one]) (by rw [r0, map_one]),
    ext_evH (rt_sq Z) (rt_ne Z) (by rw [c1, map_zero])
      (by rw [(mul_eq_zero.1 r1).resolve_left (b₁_ne Z), map_zero]),
    ext_evH (rt_sq Z) (rt_ne Z) (by rw [c2, map_zero])
      (by rw [(mul_eq_zero.1 r2).resolve_left (b₂_ne Z), map_zero])⟩

variable (Z) in
/-- Every element of `H_p` is at bounded distance from `Γ_H`. -/
theorem exists_nearH : ∃ k : ℕ, ∀ x ∈ Sh.Hp (Kv Z.p), ∃ γ : Z.Gamma,
    InH (Z.elt γ) ∧ Sh.Bd (Dc.loc Z.p) k (emb Z γ * x⁻¹) := by
  obtain ⟨k, hk⟩ := exists_cocompactH Z
  refine ⟨k + k, fun x hx ↦ ?_⟩
  obtain ⟨γ, h1, h2⟩ := hk ((spl Z).symm x⁻¹) (inH_of_hp (by
    rw [MulEquiv.apply_symm_apply]; exact inv_mem hx))
  refine ⟨γ, h1, Sh.bd_of_MB ?_⟩
  have := mb_spl h2
  rwa [map_mul, MulEquiv.apply_symm_apply] at this

end

end ShellLib
