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
public import CubicKernel.AbelianQuotients.Center

@[expose] public section

/-! # A continuous way of writing elements near a commutator as commutators -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {h x y : Z.D}

/-! ### Everywhere continuous maps -/

def CD (f : Z.D → Z.D) : Prop := ∀ v x₀, Cn (depD Z v) (depD Z v) x₀ f
def CQ (f : Z.D → ℚ) : Prop := ∀ v x₀, Cn (depD Z v) (depQ v) x₀ f

namespace CD
variable {f g : Z.D → Z.D} {r : Z.D → ℚ}
theorem id' : CD fun x : Z.D ↦ x := fun _ _ ↦ Cn.id'
theorem const (c : Z.D) : CD fun _ ↦ c := fun _ _ ↦ Cn.const c
theorem add (hf : CD f) (hg : CD g) : CD fun x ↦ f x + g x := fun v a ↦ (hf v a).add (hg v a)
theorem sub (hf : CD f) (hg : CD g) : CD fun x ↦ f x - g x := fun v a ↦ (hf v a).sub (hg v a)
theorem mul (hf : CD f) (hg : CD g) : CD fun x ↦ f x * g x := fun v a ↦ (hf v a).mulD (hg v a)
theorem pow (hf : CD f) (n : ℕ) : CD fun x ↦ f x ^ n := fun v a ↦ (hf v a).powD n
theorem adj' (hf : CD f) : CD fun x ↦ adj (f x) := fun v a ↦ (hf v a).adjD
theorem tr (hf : CD f) : CQ fun x ↦ trd (f x) := fun v a ↦ (hf v a).trD
theorem smul (hr : CQ r) (hf : CD f) : CD fun x ↦ r x • f x := fun v a ↦ (hr v a).smulD (hf v a)
end CD

namespace CQ
variable {r s : Z.D → ℚ}
theorem const (c : ℚ) : CQ fun _ : Z.D ↦ c := fun _ _ ↦ Cn.const c
theorem mul (hr : CQ r) (hs : CQ s) : CQ fun x ↦ r x * s x := fun v a ↦ (hr v a).mulQ (hs v a)
theorem sub (hr : CQ r) (hs : CQ s) : CQ fun x ↦ r x - s x := fun v a ↦ (hr v a).sub (hs v a)
end CQ

section
variable {f g i : Z.D → Z.D}

theorem CD.lf (hf : CD f) (hg : CD g) : CQ fun x ↦ Lf (f x) (g x) :=
  ((hf.sub (CD.const 1)).mul hg).tr

theorem CD.bf (hf : CD f) (hg : CD g) (hi : CD i) : CQ fun x ↦ Bf (f x) (g x) (i x) :=
  ((hi.sub ((hf.mul hi).mul hf)).mul hg).tr

theorem CD.pj' (hf : CD f) (e : Z.D) (w : Z.D) : CD fun x ↦ pj (f x) e w :=
  ((CD.const w).smul (hf.lf (CD.const e))).sub ((CD.const e).smul (hf.lf (CD.const w)))

theorem CD.st' (hf : CD f) (hg : CD g) (hi : CD i) : CD fun x ↦ st (f x) (g x) (i x) :=
  (hg.smul (hf.bf hi hi)).sub (hi.smul ((CQ.const 2).mul (hf.bf hi hg)))

theorem CD.cr' (hf : CD f) (hg : CD g) (hi : CD i) : CD fun x ↦ cr (f x) (g x) (i x) :=
  let a0 := hg.tr; let a1 := (hg.mul hf).tr; let a2 := (hg.mul (hf.pow 2)).tr
  let b0 := hi.tr; let b1 := (hi.mul hf).tr; let b2 := (hi.mul (hf.pow 2)).tr
  (((hf.pow 2).smul ((a1.mul b0).sub (a0.mul b1))).add
    (hf.smul ((a0.mul b2).sub (a2.mul b0)))).add
    ((CD.const 1).smul ((a2.mul b1).sub (a1.mul b2)))

theorem CD.wp' (hf : CD f) (a : Z.D) : CD fun x ↦ wp a (f x) :=
  let c := ((CD.const a).mul hf).sub (hf.mul (CD.const a))
  (hf.cr' c.adj' (hf.adj'.mul c.adj')).adj'.mul c

theorem CD.itw' (hf : CD f) (hg : CD g) (s : Z.D) : CD fun x ↦ itw (f x) (g x) s :=
  ((hg.adj'.mul (CD.const s)).add ((hg.sub ((CD.const 1).smul hf.tr)).mul
    ((CD.const s).mul hf))).add ((CD.const s).mul (hf.pow 2))

end

/-- Continuity at all ramified places at once. -/
theorem CD.near {f : Z.D → Z.D} (hf : CD f) (x₀ : Z.D) (n : ℕ) :
    ∃ m, ∀ x, Dm m (x - x₀) → Dm n (f x - f x₀) :=
  (exists_ram_bound (Z := Z) (fun v m ↦ ∀ x, (depD Z v).nb x₀ m x → (depD Z v).nb (f x₀) n (f x))
    (fun v _ _ hle H x hx ↦ H x ((depD Z v).anti x₀ hle hx)) fun v _ ↦ hf v x₀ n).imp
    fun _ H x hx v hv ↦ H v hv x (hx v hv)

/-! ### The section -/

theorem cm_eq_of {x y h : Z.D} (hx : x ≠ 0) (hy : y ≠ 0) (e : x * y = h * y * x) :
    x * y * x⁻¹ * y⁻¹ = h := by
  rw [e, mul_inv_cancel_right₀ hx, mul_inv_cancel_right₀ hy]

/-- Every `h ≠ 1` of norm one is a commutator. -/
theorem exists_cm (hn : nrdQ h = 1) (h1 : h ≠ 1) :
    ∃ x y : Z.D, x ≠ 0 ∧ y ≠ 0 ∧ x * y * x⁻¹ * y⁻¹ = h := by
  have hh := nonRat_of_ne_one hn h1
  obtain ⟨a, ha⟩ := exists_mid_lc hh
  have hy := (wp_aux hn hh ha).1
  have hq := onQ_wp a hn
  obtain ⟨u, hu⟩ := exists_conj_of_chi_eq (nonRat_of_onQ hn h1 hy hq) (chi_eq_of_onQ hn hq).symm
  exact ⟨u, _, u.ne_zero, hy, by rw [← Units.val_inv_eq_inv_val, ← hu, mul_inv_cancel_right₀ hy]⟩

/-- Near a nontrivial commutator `h = [x, y]`, elements of norm one are commutators of
elements depending continuously on them. -/
theorem exists_section (hn : nrdQ h = 1) (h1 : h ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (e : x * y = h * y * x) : ∃ X Y : Z.D → Z.D, CD X ∧ CD Y ∧ X h = x ∧ Y h = y ∧
      ∀ g, nrdQ g = 1 → X g * Y g = g * Y g * X g := by
  have hh := nonRat_of_ne_one hn h1
  have hq := onQ_of_conj hn hx e
  obtain ⟨a, ha⟩ := exists_mid_lc hh
  obtain ⟨-, hp⟩ := wp_aux hn hh ha
  obtain ⟨b, hb⟩ := exists_Lf_ne h1
  have r1 := exists_Bf_ne hn h1 hb (z := wp a h) fun μ ν hμ E ↦ hp (commute_of_rad hn hμ E)
  have r2 := exists_Bf_ne hn h1 hb (z := y) fun μ ν hμ E ↦ by
    have E' : y * (1 + h) = (-ν / μ) • (1 : Z.D) := by
      rw [← smul_right_inj (M := Z.D) hμ, smul_smul, mul_div_cancel₀ _ hμ, neg_smul]
      exact eq_neg_of_add_eq_zero_left E
    have c1 := (commute_of_rad hn hμ E).eq
    have c2 : (1 + h) * y = y * (1 + h) := by rw [add_mul, mul_add, one_mul, mul_one, c1]
    have k : y * (h * x * (1 + h)) = y * ((1 + h) * x) :=
      calc y * (h * x * (1 + h)) = x * (y * (1 + h)) := by
            rw [← mul_assoc, ← mul_assoc, ← c1, ← e, mul_assoc]
        _ = (1 + h) * y * x := by rw [c2, E']; simp
        _ = _ := by rw [c2, mul_assoc]
    have k' := mul_left_cancel₀ hy k
    refine hx (eq_zero_of_inv_conj hn h1 ?_)
    rw [mul_add, mul_one, add_mul, one_mul, add_comm x] at k'
    exact add_left_cancel k'
  obtain ⟨q, cq, oq, bq⟩ : ∃ q : Z.D → Z.D, CD q ∧ (∀ g, nrdQ g = 1 → OnQ g (q g)) ∧
      Bf h y (q h) ≠ 0 := by
    by_cases H : Bf h y (wp a h) = 0
    · obtain ⟨w, w1, w2⟩ := exists_both (f := fun w ↦ Bf h (pj h b w) (wp a h))
        (g := fun w ↦ Bf h (pj h b w) y)
        (fun u v ↦ by rw [pj_add, Bf_add_left]) (fun u v ↦ by rw [pj_add, Bf_add_left]) r1 r2
      refine ⟨_, CD.id'.st' (CD.id'.wp' a) (CD.id'.pj' b w),
        fun g hg ↦ onQ_st (onQ_wp a hg) (Lf_pj ..), ?_⟩
      rw [Bf_comm, Bf_st, Bf_comm h _ y, H]
      simpa using ⟨w1, w2⟩
    · exact ⟨_, CD.id'.wp' a, fun g hg ↦ onQ_wp a hg, H⟩
  have pjy : pj h b y = Lf h b • y := by rw [pj, hq.1, zero_smul, sub_zero]
  set κ := -(2 * (Lf h b * Bf h y (q h))) * Lf h b with hκ
  have κ0 : κ ≠ 0 := by simp [hκ, hb, bq]
  obtain ⟨Y, hY⟩ : ∃ Y : Z.D → Z.D, Y = fun g ↦ κ⁻¹ • st g (q g) (pj g b y) := ⟨_, rfl⟩
  have cY : CD Y := hY ▸ (CD.id'.st' cq (CD.id'.pj' b y)).smul (CQ.const _)
  have oY (g) (hg : nrdQ g = 1) : OnQ g (Y g) := hY ▸ (onQ_st (oq g hg) (Lf_pj ..)).smul _
  have Yh : Y h = y := by
    rw [hY]; dsimp only
    rw [pjy, st_of_onQ _ (hq.smul _), Bf_smul_left, smul_smul (M := ℚ) _ (Lf h b), ← hκ, inv_smul_smul₀ κ0]
  obtain ⟨s, hs⟩ := exists_seed (nonRat_of_onQ hn h1 hy hq) (chi_eq_of_onQ hn hq) e
  exact ⟨_, Y, cY.itw' (CD.id'.mul cY) s, cY, by simp only [Yh, hs], Yh,
    fun g hg ↦ itw_mul (chi_eq_of_onQ hg (oY g hg)) s⟩

end

end CubicKernel.Core.AM
