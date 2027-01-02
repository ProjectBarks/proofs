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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Embed.Count
public import ThinPart.Quaternion.Embed.Forms

@[expose] public section

set_option linter.all false

/-!
# The multiplicative group of `K(√a)` in coordinates
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace GapTheory.QF.Embed

/-- The norm of `x + y √a`. -/
def nrm {K : Type*} [CommRing K] (a x y : K) : K := x ^ 2 - a * y ^ 2

theorem nrm_mul {K : Type*} [CommRing K] (a x y u v : K) :
    nrm a (x * u + a * y * v) (x * v + y * u) = nrm a x y * nrm a u v := by
  unfold nrm; ring

theorem nrm_neg {K : Type*} [CommRing K] (a x y : K) : nrm a x (-y) = nrm a x y := by
  unfold nrm; ring

/-- Nonzero elements `x + y √a`, as a multiplicative group. -/
@[ext] structure QG {K : Type*} [Field K] (a : K) where
  x : K
  y : K
  ne : nrm a x y ≠ 0

namespace QG

variable {K : Type*} [Field K] {a : K}

/-- The norm. -/
def n (g : QG a) : K := nrm a g.x g.y

theorem n_ne (g : QG a) : g.n ≠ 0 := g.ne

instance : Mul (QG a) := ⟨fun g h => ⟨g.x * h.x + a * g.y * h.y, g.x * h.y + g.y * h.x, by
  rw [nrm_mul]; exact mul_ne_zero g.ne h.ne⟩⟩

instance : One (QG a) := ⟨⟨1, 0, by simp [nrm]⟩⟩

instance : Inv (QG a) := ⟨fun g => ⟨g.x / g.n, -g.y / g.n, by
  have := g.n_ne
  have e : nrm a (g.x / g.n) (-g.y / g.n) = g.n * g.n⁻¹ ^ 2 := by unfold n nrm; ring
  rw [e]; exact mul_ne_zero this (pow_ne_zero _ (inv_ne_zero this))⟩⟩

@[simp] theorem x_mul (g h : QG a) : (g * h).x = g.x * h.x + a * g.y * h.y := rfl
@[simp] theorem y_mul (g h : QG a) : (g * h).y = g.x * h.y + g.y * h.x := rfl
@[simp] theorem x_one : (1 : QG a).x = 1 := rfl
@[simp] theorem y_one : (1 : QG a).y = 0 := rfl
@[simp] theorem x_inv (g : QG a) : g⁻¹.x = g.x / g.n := rfl
@[simp] theorem y_inv (g : QG a) : g⁻¹.y = -g.y / g.n := rfl
@[simp] theorem n_mul (g h : QG a) : (g * h).n = g.n * h.n := nrm_mul ..
@[simp] theorem n_one : (1 : QG a).n = 1 := by simp [n, nrm]

instance : CommGroup (QG a) where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    have := g.n_ne
    ext
    · simp only [x_mul, x_inv, y_inv, x_one]
      field_simp; unfold n nrm; ring
    · simp only [y_mul, x_inv, y_inv, y_one]; ring
  mul_comm g h := by ext <;> simp <;> ring

/-- Conjugation. -/
def cj : QG a →* QG a where
  toFun g := ⟨g.x, -g.y, by rw [nrm_neg]; exact g.ne⟩
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp <;> ring

@[simp] theorem x_cj (g : QG a) : (cj g).x = g.x := rfl
@[simp] theorem y_cj (g : QG a) : (cj g).y = -g.y := rfl
@[simp] theorem n_cj (g : QG a) : (cj g).n = g.n := nrm_neg ..

theorem cj_cj (g : QG a) : cj (cj g) = g := by ext <;> simp

/-- Scalars. -/
def sc : Kˣ →* QG a where
  toFun c := ⟨c, 0, by simp [nrm]⟩
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

@[simp] theorem x_sc (c : Kˣ) : (sc c : QG a).x = c := rfl
@[simp] theorem y_sc (c : Kˣ) : (sc c : QG a).y = 0 := rfl
@[simp] theorem n_sc (c : Kˣ) : (sc c : QG a).n = (c : K) ^ 2 := by simp [n, nrm]

theorem sc_inj : Function.Injective (sc : Kˣ →* QG a) := fun _ _ h =>
  Units.ext (congrArg x h)

/-- The norm as a homomorphism. -/
def nh : QG a →* Kˣ where
  toFun g := Units.mk0 g.n g.ne
  map_one' := Units.ext n_one
  map_mul' g h := Units.ext (n_mul g h)

@[simp] theorem val_nh (g : QG a) : (nh g : K) = g.n := rfl

theorem trc_eq (g : QG a) : trc cj g = sc (nh g) := by
  rw [trc_apply]; ext
  · simp [n, nrm]; ring
  · simp; ring

theorem mem_ker_trc {g : QG a} : g ∈ (trc (cj (a := a))).ker ↔ g.n = 1 := by
  rw [MonoidHom.mem_ker, trc_eq, ← map_one (sc (a := a)), sc_inj.eq_iff, Units.ext_iff]; rfl

theorem mem_ker_dif [CharZero K] {g : QG a} : g ∈ (dif (cj (a := a))).ker ↔ g.y = 0 := by
  rw [MonoidHom.mem_ker, dif_apply, div_eq_one, QG.ext_iff]
  simp only [x_cj, y_cj, true_and]
  constructor
  · intro h; have : 2 * g.y = 0 := by linear_combination h
    simpa using this
  · intro h; simp [h]

theorem ker_dif [CharZero K] : (dif (cj (a := a))).ker = (sc (a := a)).range := by
  ext g
  rw [mem_ker_dif]
  constructor
  · intro h
    have hx : g.x ≠ 0 := fun hx => g.ne (by simp [nrm, hx, h])
    exact ⟨Units.mk0 _ hx, by ext <;> simp [h]⟩
  · rintro ⟨c, rfl⟩; rfl

theorem dif_eq_iff {g h : QG a} : dif cj h = g ↔ h = g * cj h := by
  rw [dif_apply, div_eq_iff_eq_mul]

/-- Hilbert's Theorem 90. -/
theorem ker_trc_le [CharZero K] (ha : a ≠ 0) : (trc (cj (a := a))).ker ≤ (dif cj).range := by
  intro g hg
  rw [mem_ker_trc] at hg
  unfold n nrm at hg
  by_cases h : nrm a (1 + g.x) g.y = 0
  · unfold nrm at h
    have hx : g.x = -1 := by linear_combination (1 / 2 : K) * h - (1 / 2 : K) * hg
    have hy : g.y = 0 := by
      have : a * g.y ^ 2 = 0 := by rw [hx] at hg; linear_combination -hg
      simpa [ha] using this
    refine ⟨⟨0, 1, by simpa [nrm] using ha⟩, dif_eq_iff.2 ?_⟩
    ext <;> simp [hx, hy]
  · refine ⟨⟨1 + g.x, g.y, h⟩, dif_eq_iff.2 ?_⟩
    ext
    · simp; linear_combination -hg
    · simp; ring

end QG

/-- The norm group of `K(√a)`. -/
def nrms {K : Type*} [Field K] (a : K) : Subgroup Kˣ := (QG.nh (a := a)).range

theorem mem_nrms {K : Type*} [Field K] {a : K} {g : Kˣ} : g ∈ nrms a ↔ IsNorm a (g : K) :=
  ⟨fun ⟨h, hh⟩ => ⟨h.x, h.y, (congrArg Units.val hh).symm⟩,
    fun ⟨x, y, h⟩ => ⟨⟨x, y, fun h0 => g.ne_zero (h.trans h0)⟩, Units.ext h.symm⟩⟩

end GapTheory.QF.Embed

end
