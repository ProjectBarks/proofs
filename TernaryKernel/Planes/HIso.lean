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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Plane

/-!
# `H = SL₁(D)`

* `alg Z : Full.Alg` is `D = (-δ, -b₁b₂)_ℚ`, with `k = ℚ` definitionally.
* `hSetup Z : Full.Setup` has `S = {Z.p}`; `hBg Z` is its `QInputs.Bg`.
* `hHom Z : (alg Z).G →* Z.G` and `hLoc Z v : (alg Z).Gv v →* Z.Gv v` (trivial at `p`, like
  `Z.toLoc`) embed `SL₁(D)` onto `{g | InH (mat g)}`. `hGloc Z v` lands in `Z.Gloc v` at
  every place.
* `shift Z` compares depths: `(hSetup Z).InK v (n + sh Z v) u → Z.InK v n (hLoc Z v u)` and
  conversely, where `sh Z v = ord_v (shift Z)`. Uniform bounds and almost-everywhere
  equality follow.
* `hApprox` is strong approximation for `H` in the form of `CoreLib.StrongApprox`.

The same for the other coordinate planes is in `TernaryKernel.Planes.Plane` (`pAlg`, `pSetup`,
`pHom`, `pLoc`, `pApprox`). `TernaryKernel.Planes.Block` has the block `bq c₁ c₂` for arbitrary
coefficients.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel

noncomputable section

variable (Z : Setup)

/-- `D = (-δ, -b₁b₂)_ℚ`. -/
abbrev alg : Full.Alg := pAlg Z 0

/-- The setup of `D` with `S = {p}`. -/
abbrev hSetup : Full.Setup := pSetup Z 0

theorem alg_k : (alg Z).k = ℚ := rfl
theorem alg_a : (alg Z).a = -(Z.δ : ℚ) := rfl
theorem alg_b : (alg Z).b = -((Z.b₁ : ℚ) * Z.b₂) := rfl
theorem hSetup_S : (hSetup Z).S = {Z.p} := rfl
theorem hSetup_alg : (hSetup Z).toAlg = alg Z := rfl

/-- The background facts of the quaternion library for `hSetup Z`. -/
theorem hBg : QInputs.Bg (hSetup Z) := pBg Z 0

/-- `SL₁(D) → G(ℚ)`. -/
def hHom : (alg Z).G →* Z.G := pHom Z 0

/-- `SL₁(D_v) → G_v`; trivial at `p`. -/
def hLoc (v : Place) : (alg Z).Gv v →* Z.Gv v := pLoc Z 0 v

/-- `SL₁(D_v) → G(ℚ_v)`, at every place. -/
def hGloc (v : Place) : (alg Z).Gv v →* Z.Gloc v := pGloc Z 0 v

variable {Z}

theorem mat_hHom (u : (alg Z).G) :
    mat (hHom Z u) = put 0 (bq (Z.b₁ : ℚ) Z.b₂ u.val) := rfl

theorem mat_hLoc {v : Place} (hv : v ≠ Z.p) (u : (alg Z).Gv v) :
    Z.lval (hLoc Z v u) = put 0 (bq (Z.b₁ : Kv v) Z.b₂ u.val) := mat_pLoc hv u

theorem hHom_inj : Function.Injective (hHom Z) := pHom_inj

theorem mem_range_hHom (g : Z.G) : g ∈ (hHom Z).range ↔ InH (mat g) :=
  (mem_range_pHom g).trans (fix_zero _)

theorem hLoc_inj {v : Place} (hv : v ≠ Z.p) : Function.Injective (hLoc Z v) := pLoc_inj hv

theorem mem_range_hLoc {v : Place} (hv : v ≠ Z.p) (g : Z.Gv v) :
    g ∈ (hLoc Z v).range ↔ InH (Z.lval g) :=
  (mem_range_pLoc hv g).trans (fix_zero _)

theorem mem_range_hGloc {v : Place} (g : Z.Gloc v) : g ∈ (hGloc Z v).range ↔ InH (mat g) :=
  (mem_range_pGloc g).trans (fix_zero _)

theorem toLoc_hHom (v : Place) (u : (alg Z).G) :
    Z.toLoc v (hHom Z u) = hLoc Z v ((alg Z).toLoc v u) := toLoc_pHom v u

/-! ## Depths -/

variable (Z) in
/-- A modulus whose order at `v` bounds the discrepancy of the two filtrations. -/
def shift : ℕ := (exists_cmp Z 0).choose

variable (Z) in
/-- The discrepancy of the two filtrations at `v`. -/
def sh (v : Place) : ℕ := (shift Z).factorization v.prime

theorem shift_ne : shift Z ≠ 0 := (exists_cmp Z 0).choose_spec.1

theorem inK_hLoc {v : Place} (hv : v ≠ Z.p) {n : ℕ} {u : (alg Z).Gv v}
    (h : (hSetup Z).InK v (n + sh Z v) u) : Z.InK v n (hLoc Z v u) :=
  ((exists_cmp Z 0).choose_spec.2 v hv n u).1 h

theorem inK_of_hLoc {v : Place} (hv : v ≠ Z.p) {n : ℕ} {u : (alg Z).Gv v}
    (h : Z.InK v (n + sh Z v) (hLoc Z v u)) : (hSetup Z).InK v n u :=
  ((exists_cmp Z 0).choose_spec.2 v hv n u).2 h

theorem sh_le (v : Place) : sh Z v ≤ shift Z := Nat.factorization_lt _ shift_ne |>.le

/-- Uniform comparison in both directions. -/
theorem exists_uniform (Z : Setup) : ∃ c : ℕ, ∀ v : Place, v ≠ Z.p → ∀ (n : ℕ) (u : (alg Z).Gv v),
    ((hSetup Z).InK v (n + c) u → Z.InK v n (hLoc Z v u)) ∧
    (Z.InK v (n + c) (hLoc Z v u) → (hSetup Z).InK v n u) :=
  ⟨shift Z, fun v hv n u => ⟨fun h => inK_hLoc hv
    ((hBg Z).grp.2.2.2.1.anti v _ _ _ (Nat.add_le_add_left (sh_le v) n) h),
    fun h => inK_of_hLoc hv (inK_anti (Nat.add_le_add_left (sh_le v) n) h)⟩⟩

/-- At almost every place the two filtrations agree. -/
theorem finite_sh (Z : Setup) : {v : Place | sh Z v ≠ 0}.Finite :=
  (finite_dvd shift_ne).subset fun _ h => Nat.dvd_of_factorization_pos h

theorem inK_hLoc_iff {v : Place} (hv : v ≠ Z.p) (h : sh Z v = 0) (n : ℕ) (u : (alg Z).Gv v) :
    Z.InK v n (hLoc Z v u) ↔ (hSetup Z).InK v n u :=
  ⟨fun H => inK_of_hLoc hv (by rwa [h]), fun H => inK_hLoc hv (by rwa [h])⟩

/-- The level-0 groups agree at almost every place. -/
theorem finite_inK_ne (Z : Setup) :
    {v : Place | ¬ ∀ u : (alg Z).Gv v, Z.InK v 0 (hLoc Z v u) ↔ (hSetup Z).InK v 0 u}.Finite :=
  ((finite_sh Z).insert Z.p).subset fun v hv => by
    by_contra h
    rw [Set.mem_insert_iff, not_or] at h
    exact hv (inK_hLoc_iff h.1 (not_not.1 h.2) 0)

/-! ## Strong approximation -/

/-- Strong approximation for `H`, with arbitrary depths on `T`. -/
theorem hApprox' (T : Finset Place) (g : ∀ v, Z.Gv v)
    (hg : ∀ v ∈ T, v ≠ Z.p → InH (Z.lval (g v))) (n : Place → ℕ) :
    ∃ x : Z.G, InH (mat x) ∧ (∀ v ∈ T, Z.InK v (n v) ((g v)⁻¹ * Z.toLoc v x)) ∧
      ∀ v ∉ T, Z.InK v 0 (Z.toLoc v x) := by
  obtain ⟨x, hx, h⟩ := pApprox (k := 0) T g (fun v hv hp => (fix_zero _).2 (hg v hv hp)) n
  exact ⟨x, (fix_zero _).1 hx, h⟩

/-- Strong approximation for `H`, in the form of `CoreLib.StrongApprox`. -/
theorem hApprox (T : Finset Place) (g : ∀ v, Z.Gv v)
    (hg : ∀ v ∈ T, v ≠ Z.p → InH (Z.lval (g v))) (n : ℕ) :
    ∃ x : Z.G, InH (mat x) ∧ (∀ v ∈ T, Z.InKn v n ((g v)⁻¹ * Z.toLoc v x)) ∧
      ∀ v ∉ T, Z.InK v 0 (Z.toLoc v x) :=
  hApprox' T g hg fun v => n.factorization v.prime

end

end PlaneLib
