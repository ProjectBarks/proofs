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

public import QuaternionKernel.Semilocal.Env

/-!
# Density of finite-index subgroups near `1`

A subgroup of `SL₁(D)` containing all `m`-th powers is dense in some congruence subgroup
of the filtration on a finite set of places.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open QuaternionKernel NumberField
open QuaternionKernel.Algebra (Q)
open QuaternionKernel.Approx.Ctx (At)
open Semilocal (Env)


namespace Metaplectic

noncomputable section

namespace Sem

open QuaternionKernel.Approx

variable {k : Type} [Field k] [NumberField k]

section Alg

variable {X : Ctx k} {w : X.D}

theorem nrd_one_add_pure (hw : w.re = 0) : nrd (1 + w) = 1 + nrd w := by
  simp [nrd, hw]; ring

theorem nrd_one_add_pure_ne (hw : w.re = 0) : nrd (1 + w) ≠ 0 :=
  X.div _ fun h => by simpa [hw] using congrArg QuaternionAlgebra.re h

theorem sqn_sub_one (hw : w.re = 0) :
    sqn (1 + w) - 1 = (nrd (1 + w))⁻¹ • ((1 + w) * (w + w)) := by
  have h0 := nrd_one_add_pure_ne hw
  have e : (1 + w) * (w + w) = (1 + w) * (1 + w) - nrd (1 + w) • (1 : X.D) := by
    ext <;> simp [nrd, hw] <;> ring
  rw [e, smul_sub, inv_smul_smul₀ h0, sqn]

theorem pure_sqn_sub (hw : w.re = 0) :
    pure (sqn (1 + w)) - (w + w) = (-nrd w * (nrd (1 + w))⁻¹) • (w + w) := by
  have h0 := nrd_one_add_pure_ne hw
  rw [nrd_one_add_pure hw] at h0 ⊢
  rw [sqn, nrd_one_add_pure hw]
  ext <;> simp [hw] <;> field_simp <;> ring

end Alg

variable {X : Ctx k} {V : Finset (Place k)} (μ : QuaternionKernel.Approx.Mod V)

/-- A deep element with prescribed pure part, up to a quadratic error. -/
theorem exists_near_vec {r : ℕ} (hr : 1 ≤ r) {w : X.D} (hw : w ∈ X.Lv μ r) :
    ∃ g ∈ X.Fv μ r, pure g.val - (w + w) ∈ X.Lv μ (r + r) := by
  have h0 := nrd_one_add_pure_ne hw.1
  have hinv : ∀ v ∈ V, nv v (nrd (1 + w))⁻¹ = 1 := fun v hv => by
    have hlt : μ.t r v < 1 := pow_lt_one₀ (norm_nonneg _) (μ.lt v hv) (by omega)
    have h1 : nv v (nrd w) < 1 := ((hw.2 v hv).nrd.trans
      (mul_le_of_le_one_left (μ.t_pos r v).le (μ.t_le_one r v))).trans_lt hlt
    have h2 : ‖QuaternionKernel.Algebra.emb v (nrd (1 + w))‖ = 1 := by
      rw [nrd_one_add_pure hw.1, map_add, map_one, ← norm_one (α := Kv v)]
      exact QuaternionKernel.Algebra.norm_eq_of_sub_lt (by simpa using h1)
    rw [nv, map_inv₀, norm_inv, h2, inv_one]
  have hw2 : w + w ∈ X.Lv μ r := add_mem hw hw
  refine ⟨⟨sqn (1 + w), nrd_sqn h0⟩, Ctx.mem_F.2 fun v hv => ?_, ⟨?_, fun v hv => ?_⟩⟩
  · change At v _ (sqn (1 + w) - 1)
    rw [sqn_sub_one hw.1]
    have hx : At v 1 (1 + w) := (Ctx.at_one v).add ((hw.2 v hv).mono (μ.t_le_one r v))
    have := ((hx.mul (hw2.2 v hv)).smul (nrd (1 + w))⁻¹)
    rwa [hinv v hv, one_mul, one_mul] at this
  · rw [pure_sqn_sub hw.1]; simp [hw.1]
  · change At v _ (pure (sqn (1 + w)) - (w + w))
    rw [pure_sqn_sub hw.1]
    refine ((hw2.2 v hv).smul _).mono ?_
    rw [QuaternionKernel.Approx.nv_mul, hinv v hv, mul_one, μ.t_add]
    refine mul_le_mul_of_nonneg_right ?_ (μ.t_pos r v).le
    have := (hw.2 v hv).nrd
    simp only [nv, map_neg, norm_neg] at this ⊢
    exact this.trans (mul_le_of_le_one_left (μ.t_pos r v).le (μ.t_le_one r v))

/-- A subgroup containing all `m`-th powers is dense near `1`. -/
theorem exists_dense_of_pow (H : Subgroup X.G) {m : ℕ} (hm : 0 < m)
    (hH : ∀ g : X.G, g ^ m ∈ H) :
    ∃ r, ∀ g ∈ X.Fv μ r, ∀ e, ∃ x ∈ H, x⁻¹ * g ∈ X.Fv μ e := by
  let e := (Fintype.equivFin (Fin 4 × QuaternionKernel.Approx.BI k)).symm
  let Z := fun i => X.pgen (e i)
  let Y := fun i => m • (Z i + Z i)
  have hZ : ∀ i, Z i ∈ X.Lv μ 0 := fun i =>
    ⟨rfl, fun v _ => by rw [μ.t_zero]; exact (Ctx.inO_gen (e i) v).pure⟩
  obtain ⟨δ, hδ⟩ := Ctx.exists_spans μ Y (fun i => nsmul_mem (add_mem (hZ i) (hZ i)) m)
    fun p => by
      obtain ⟨i, rfl⟩ := e.surjective p
      have h2 : ((2 * m : ℕ) : ℚ) ≠ 0 := by positivity
      have : X.pgen (e i) = ((2 * m : ℕ) : ℚ)⁻¹ • Y i := by
        rw [eq_comm, inv_smul_eq_iff₀ h2, Nat.cast_smul_eq_nsmul, mul_comm, mul_smul, two_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set r := δ + 2 with hr
  have hw : ∀ i, ((μ.M : k) ^ r) • Z i ∈ X.Lv μ r := fun i => by
    simpa using (Ctx.smul_mem_L_iff μ 0 r _).2 (hZ i)
  choose g hg hgv using fun i => exists_near_vec μ (by omega) (hw i)
  have hS := Ctx.spans_scale μ hδ r (u := 1) (fun v _ => by simp [nv]) one_ne_zero
  have hS' : (X.filt μ).Spans (fun i => pure (g i ^ m).val) (r + δ) := by
    refine hS.shift 0 fun i => ?_
    have h1 : pure (g i ^ m).val - m • pure (g i).val ∈ X.Lv μ (r + δ + 1) :=
      Filt.vec_pow (P := X.filt μ) (r := r) (show 2 ≤ r by omega)
        (show r + δ + 1 + 0 ≤ r + r by omega) (hg i) m
    have h2 : m • (pure (g i).val - (((μ.M : k) ^ r) • Z i + ((μ.M : k) ^ r) • Z i)) ∈
        X.Lv μ (r + δ + 1) :=
      nsmul_mem ((X.filt μ).L_anti (show r + δ + 1 ≤ r + r by omega) (hgv i)) m
    have h3 := add_mem h1 h2
    change pure (g i ^ m).val - μ.M ^ 0 • (((μ.M : k) ^ r * 1) • m • (Z i + Z i)) ∈
      X.Lv μ (r + δ + 1)
    convert h3 using 1
    rw [pow_zero, one_smul, mul_one, smul_comm ((μ.M : k) ^ r) m, smul_add, smul_sub]
    abel
  exact ⟨r + δ, fun x hx e => Filt.fill (P := X.filt μ) (r := r) (δ := δ)
    (show 2 ≤ r by omega) (show δ + 0 + 1 < r by omega) H (fun i => g i ^ m)
    (fun i => hH _) (fun i => pow_mem (hg i) m) hS' hx e⟩

/-! ### Transfer to `E.U` -/

/-- The inclusion of `SL₁(D)` into `Dˣ`. -/
def toUnit (X : Ctx k) : X.G →* X.Dˣ where
  toFun g := ⟨g.val, star g.val, by rw [QuaternionKernel.Algebra.mul_star_self, g.norm_eq]; rfl,
    by rw [QuaternionKernel.Algebra.star_mul_self', g.norm_eq]; rfl⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp] theorem val_toUnit (g : X.G) : (toUnit X g : X.D) = g.val := rfl

theorem toUnit_mem_S {E : Env k} (g : E.X.G) : toUnit E.X g ∈ E.S := g.norm_eq

theorem exists_toUnit {E : Env k} {u : E.U} (hu : u ∈ E.S) : ∃ g, toUnit E.X g = u :=
  ⟨⟨u, hu⟩, Units.ext rfl⟩

theorem toUnit_mem_F {E : Env k} {r : ℕ} {g : E.X.G} :
    toUnit E.X g ∈ E.F r ↔ g ∈ E.X.Fv E.μ (r + 3) := by
  rw [Ctx.mem_F]
  exact ⟨fun h => h.1, fun h => ⟨h, g.norm_eq⟩⟩

/-- A normal subgroup of finite index in `E.S` is dense in some `E.F r`. -/
theorem exists_dense {E : Env k} {N : Subgroup E.U}
    (hnorm : ∀ g ∈ E.S, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hfin : N.relIndex E.S ≠ 0) :
    ∃ r, ∀ g ∈ E.F r, ∀ e : ℕ, ∃ n ∈ N, n⁻¹ * g ∈ E.F e := by
  have : (N.subgroupOf E.S).Normal := ⟨fun n hn g => hnorm g g.2 n hn⟩
  obtain ⟨r, hr⟩ := exists_dense_of_pow E.μ (N.comap (toUnit E.X)) (Nat.pos_of_ne_zero hfin)
    fun g => by
      have := (N.subgroupOf E.S).pow_index_mem ⟨toUnit E.X g, toUnit_mem_S g⟩
      rw [Subgroup.mem_comap, map_pow]
      exact this
  refine ⟨r, fun u hu e => ?_⟩
  obtain ⟨g, rfl⟩ := exists_toUnit hu.2
  obtain ⟨x, hx, hxg⟩ := hr g ((E.X.filt E.μ).F_anti (Nat.le_add_right r 3)
    (toUnit_mem_F.1 hu)) (e + 3)
  exact ⟨toUnit E.X x, hx, by rw [← map_inv, ← map_mul]; exact toUnit_mem_F.2 hxg⟩

end Sem

end

end Metaplectic
