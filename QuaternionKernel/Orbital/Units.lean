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

public import QuaternionKernel.Orbital.Cover
public import QuaternionKernel.Orbital.Quad

/-!
# Lemma 16: the norm-one units of a quadratic extension

`Split Q ι` chooses one place of `L` above each archimedean place of `k` that splits in `L`.
The main result `exists_separated_lg` gives, for fixed `k` and `r`, a set of at least
`c · Reg_L` points of `ι → ℝ` that are `r`-separated modulo `lg U^1`.
-/

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.Units Module
open NumberField.Units.dirichletUnitTheorem

namespace QuaternionKernel.Orbital

noncomputable section

theorem Lg_inv {K : Type} [Field K] (x : (𝓞 K)ˣ) (w : InfinitePlace K) :
    Lg x⁻¹ w = -Lg x w := by
  have h := Lg_mul x x⁻¹ w
  have h1 : Lg (1 : (𝓞 K)ˣ) w = 0 := by simp [Lg]
  rw [mul_inv_cancel, h1] at h
  linarith

theorem Lg_div {K : Type} [Field K] (x y : (𝓞 K)ˣ) (w : InfinitePlace K) :
    Lg (x / y) w = Lg x w - Lg y w := by
  rw [div_eq_mul_inv, Lg_mul, Lg_inv, sub_eq_add_neg]

theorem Lg_up {k L : Type} [Field k] [Field L] [_root_.Algebra k L] (a : (𝓞 k)ˣ)
    (v : InfinitePlace L) : Lg (up L a) v = v.mult * Real.log (under k v a) := rfl

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]

namespace Quad

variable (Q : Quad k L)

/-- Half the sum of the coordinates above `w`. -/
def sym (X : InfinitePlace L → ℝ) (w : InfinitePlace k) : ℝ := fib X w / 2

/-- The antisymmetric coordinate at `v`. -/
def asym (X : InfinitePlace L → ℝ) (v : InfinitePlace L) : ℝ := (X v - X (Q.conj v)) / v.mult

theorem asym_conj (X : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    Q.asym X (Q.conj v) = -Q.asym X v := by
  simp only [asym, conj_conj, mult_conj]; ring

theorem asym_sub (X Y : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    Q.asym (fun v => X v - Y v) v = Q.asym X v - Q.asym Y v := by
  simp only [asym]; ring

theorem asym_add (X Y : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    Q.asym (fun v => X v + Y v) v = Q.asym X v + Q.asym Y v := by
  simp only [asym]; ring

/-- The symmetric part at `v`. -/
theorem avg_eq (X : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    (X v + X (Q.conj v)) / 2 = v.mult / (under k v).mult * sym X (under k v) := by
  have h := Q.fib_under X v
  have hn := mult_coe_ne_zero (w := under k v)
  rw [sym]
  field_simp
  linear_combination -h

theorem avg_add (X : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    X v = (X v + X (Q.conj v)) / 2 + v.mult / 2 * Q.asym X v := by
  have hm := mult_coe_ne_zero (w := v)
  rw [asym]; field_simp; ring

theorem asym_of_odd {X : InfinitePlace L → ℝ} (h : ∀ v, X (Q.conj v) = -X v)
    (v : InfinitePlace L) : Q.asym X v = 2 * X v / v.mult := by
  rw [asym, h]; ring

theorem asym_Lg_up (a : (𝓞 k)ˣ) (v : InfinitePlace L) : Q.asym (Lg (up L a)) v = 0 := by
  simp [asym, Lg_up]

theorem Lg_conj_of_mem {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) (v : InfinitePlace L) :
    Lg u (Q.conj v) = -Lg u v := by
  rw [Lg_conj, Q.conjU_of_mem hu, Lg_inv]

omit [NumberField k] [NumberField L] in
theorem ratio_le_two (v : InfinitePlace L) :
    0 ≤ (v.mult : ℝ) / (under k v).mult ∧ (v.mult : ℝ) / (under k v).mult ≤ 2 :=
  ⟨by positivity, (div_le_self (by positivity) one_le_mult).trans (mult_le_two v)⟩

/-- A coordinate is controlled by its symmetric and antisymmetric parts. -/
theorem abs_le_of_parts {Y : InfinitePlace L → ℝ} {A B : ℝ} (v : InfinitePlace L)
    (hA : |(Y v + Y (Q.conj v)) / 2| ≤ A) (hB : |Q.asym Y v| ≤ B) : |Y v| ≤ A + B := by
  have hm : (v.mult : ℝ) / 2 ≤ 1 := by linarith [mult_le_two v]
  rw [Q.avg_add Y v]
  refine (abs_add_le _ _).trans (add_le_add hA ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v.mult / 2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hB

end Quad

/-- A choice of one place of `L` above each archimedean place of `k` that splits in `L`. -/
structure Split (Q : Quad k L) (ι : Type) where
  pl : ι → InfinitePlace L
  moved : ∀ i, Q.conj (pl i) ≠ pl i
  inj : Function.Injective fun i => under k (pl i)
  cover : ∀ v, Q.conj v ≠ v → ∃ i, under k (pl i) = under k v

/-- The canonical indexing by the split places of `k`. -/
def Quad.split (Q : Quad k L) :
    Split Q {w : InfinitePlace k // Q.conj (above L w) ≠ above L w} where
  pl w := above L w.1
  moved w := w.2
  inj i j h := Subtype.ext (by simpa only [under_above] using h)
  cover v hv := by
    refine ⟨⟨under k v, fun h => hv ?_⟩, under_above _⟩
    rcases Q.eq_or_eq_conj (under_above (L := L) (under k v)) with e | e
    · rw [e]; exact h
    · rw [e, Q.conj_conj]; exact h.symm

namespace Split

variable {Q : Quad k L} {ι : Type} (S : Split Q ι)

/-- `lg x = (2 log |x|_v)`. -/
def lg (x : L) (i : ι) : ℝ := 2 * Real.log (S.pl i x)

/-- The antisymmetric coordinates. -/
def anti (X : InfinitePlace L → ℝ) (i : ι) : ℝ := Q.asym X (S.pl i)

theorem anti_Lg {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) : S.anti (Lg u) = S.lg u := by
  funext i
  have hm := mult_coe_ne_zero (w := S.pl i)
  rw [anti, Q.asym_of_odd (Q.Lg_conj_of_mem hu), lg, Lg]
  field_simp

theorem cases_place (v : InfinitePlace L) :
    Q.conj v = v ∨ (∃ i, v = S.pl i) ∨ ∃ i, v = Q.conj (S.pl i) := by
  by_cases h : Q.conj v = v
  · exact Or.inl h
  obtain ⟨i, hi⟩ := S.cover v h
  exact Or.inr ((Q.eq_or_eq_conj hi).imp (fun e => ⟨i, e⟩) fun e => ⟨i, e⟩)

theorem abs_asym_le {Y : InfinitePlace L → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |S.anti Y i| ≤ B) (v : InfinitePlace L) : |Q.asym Y v| ≤ B := by
  rcases S.cases_place v with e | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa [Quad.asym, e] using hB
  · exact h i
  · rw [Q.asym_conj, abs_neg]; exact h i

/-- `lg U^1` as an additive subgroup. -/
def lgGroup : AddSubgroup (ι → ℝ) where
  carrier := {x | ∃ u ∈ Q.U1, S.lg u = x}
  zero_mem' := ⟨1, Q.U1.one_mem, by funext i; simp [lg]⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    refine ⟨u * u', Q.U1.mul_mem hu hu', ?_⟩
    funext i
    simp only [lg, coe_mul, map_mul, Pi.add_apply]
    rw [Real.log_mul (pos_at_place u _).ne' (pos_at_place u' _).ne', mul_add]
  neg_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, Q.U1.inv_mem hu, ?_⟩
    rw [← S.anti_Lg (Q.U1.inv_mem hu), ← S.anti_Lg hu]
    funext i
    simp only [anti, Quad.asym, Lg_inv, Pi.neg_apply]; ring

theorem mem_lgGroup {x : ι → ℝ} : x ∈ S.lgGroup ↔ ∃ u ∈ Q.U1, S.lg u = x := Iff.rfl

theorem abs_Lg_le {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |S.lg u i| ≤ B) (v : InfinitePlace L) : |Lg u v| ≤ B := by
  have := Q.abs_le_of_parts (Y := Lg u) (A := 0) v (by simp [Q.Lg_conj_of_mem hu])
    (S.abs_asym_le hB (by rwa [S.anti_Lg hu]) v)
  rwa [zero_add] at this

/-- The kernel of `lg` on `U^1` consists of roots of unity. -/
theorem mem_torsion_of_lg {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) (h : S.lg u = 0) : u ∈ torsion L := by
  rw [mem_torsion]
  intro v
  exact mult_log_place_eq_zero.1 (abs_nonpos_iff.1 (S.abs_Lg_le hu le_rfl (by simp [h]) v))

include S in
theorem card_le [Fintype ι] : Fintype.card ι ≤ finrank ℚ k :=
  (Fintype.card_le_of_injective _ S.inj).trans (card_place_le k)

section Lift

variable [Fintype ι]

open scoped Classical in
/-- The extension of `p` to an antisymmetric function on the places of `L`. -/
def lift (p : ι → ℝ) (v : InfinitePlace L) : ℝ :=
  ∑ i, ((if S.pl i = v then p i else 0) - (if Q.conj (S.pl i) = v then p i else 0))

omit [Fintype ι] in
theorem pl_inj {i j : ι} (h : S.pl i = S.pl j) : i = j := S.inj (congrArg (under k) h)

omit [Fintype ι] in
theorem pl_ne_conj (i j : ι) : S.pl i ≠ Q.conj (S.pl j) := by
  intro h
  obtain rfl : i = j := S.inj (by simp only [h, Quad.under_conj])
  exact S.moved i h.symm

theorem lift_pl (p : ι → ℝ) (i : ι) : S.lift p (S.pl i) = p i := by
  classical
  rw [lift, Finset.sum_eq_single i]
  · simp [(S.pl_ne_conj i i).symm]
  · intro j _ hj
    simp [mt S.pl_inj hj, (S.pl_ne_conj i j).symm]
  · simp

theorem lift_conj (p : ι → ℝ) (v : InfinitePlace L) : S.lift p (Q.conj v) = -S.lift p v := by
  classical
  rw [lift, lift, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : S.pl i = Q.conj v ↔ Q.conj (S.pl i) = v := by
    constructor <;> intro h
    · rw [h, Q.conj_conj]
    · rw [← h, Q.conj_conj]
  have h2 : Q.conj (S.pl i) = Q.conj v ↔ S.pl i = v := by
    constructor <;> intro h
    · simpa using congrArg Q.conj h
    · rw [h]
  simp only [h1, h2]; ring

/-- The lift of `p` to full logarithmic coordinates. -/
def ctr (p : ι → ℝ) (v : InfinitePlace L) : ℝ := v.mult / 2 * S.lift p v

theorem ctr_conj (p : ι → ℝ) (v : InfinitePlace L) : S.ctr p (Q.conj v) = -S.ctr p v := by
  simp only [ctr, lift_conj, Quad.mult_conj]; ring

theorem anti_ctr (p : ι → ℝ) : S.anti (S.ctr p) = p := by
  funext i
  have hm := mult_coe_ne_zero (w := S.pl i)
  rw [anti, Q.asym_of_odd (S.ctr_conj p), ctr, lift_pl]
  field_simp

open scoped Classical in
/-- If `P + lg U^1` covers `ι → ℝ` at radius `r`, the regulator of `L` is controlled. -/
theorem regulator_le_of_cover {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hk : ∀ y : InfinitePlace k → ℝ, ∑ w, y w = 0 → ∃ a : (𝓞 k)ˣ, ∀ w, |y w - Lg a w| ≤ ρ)
    (P : Finset (ι → ℝ)) (hP : ∀ x, ∃ p ∈ P, ∃ l ∈ S.lgGroup, ‖x - p - l‖ ≤ r) :
    regulator L ≤ P.card * (2 * (2 * ρ + r)) ^ Fintype.card {w : InfinitePlace L // w ≠ w₀} := by
  refine covolume_le_of_cover (unitLattice L) P (fun p w => S.ctr p w) (by positivity)
    fun x => ?_
  let X := ext x
  obtain ⟨a, ha⟩ := hk (Quad.sym X) (by
    simp only [Quad.sym, ← Finset.sum_div, Quad.sum_fib, X, sum_ext, zero_div])
  obtain ⟨p, hp, _, ⟨u, hu, rfl⟩, hd⟩ := hP (S.anti X)
  refine ⟨p, hp, _, (mem_unitLattice_iff _).2 ⟨up L a * u, rfl⟩, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro w
  let Y : InfinitePlace L → ℝ := fun v => X v - (Lg (up L a) v + Lg u v) - S.ctr p v
  have hY : x w - Lg (up L a * u) w - S.ctr p w = Y w := by
    simp only [Y, X, ext_coe, Lg_mul]
  change |x w - Lg (up L a * u) w - S.ctr p w| ≤ _
  rw [hY]
  refine Q.abs_le_of_parts w.1 ?_ (S.abs_asym_le hr (fun i => ?_) w.1)
  · have e : (Y w + Y (Q.conj w)) / 2 =
        w.1.mult / (under k w.1).mult * (Quad.sym X (under k w.1) - Lg a (under k w.1)) := by
      rw [mul_sub, ← Q.avg_eq]
      have hn := mult_coe_ne_zero (w := under k w.1)
      have e2 : (w.1.mult : ℝ) / (under k w.1).mult * Lg a (under k w.1) = Lg (up L a) w := by
        rw [Lg_up, Lg]; field_simp
      rw [e2]
      simp only [Y, Q.Lg_conj_of_mem hu, S.ctr_conj, Q.Lg_conj, Quad.conjU_up]
      ring
    obtain ⟨h0, h2⟩ := Quad.ratio_le_two (k := k) w.1
    rw [e, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h2 (ha _) (abs_nonneg _) (by norm_num)
  · have e : S.anti Y i = (S.anti X - p - S.lg u) i := by
      rw [← S.anti_Lg hu, Pi.sub_apply, Pi.sub_apply, ← congrFun (S.anti_ctr p) i]
      simp only [anti, Y]
      rw [Q.asym_sub, Q.asym_sub, Q.asym_add, Q.asym_Lg_up]
      ring
    rw [e]
    exact (norm_le_pi_norm _ i).trans hd

end Lift

end Split

/-- The constant of Lemma 16. -/
theorem exists_regulator_bound (k : Type) [Field k] [NumberField k] {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [_root_.Algebra k L] (Q : Quad k L)
      (ι : Type) [Fintype ι] (S : Split Q ι) (P : Finset (ι → ℝ)),
      (∀ x, ∃ p ∈ P, ∃ l ∈ S.lgGroup, ‖x - p - l‖ ≤ r) → regulator L ≤ P.card * C := by
  classical
  obtain ⟨ρ, hρ, hk⟩ := exists_unit_near k
  let b : ℝ := max 1 (2 * (2 * ρ + r))
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨b ^ (2 * finrank ℚ k), by positivity, fun L _ _ _ Q ι _ S P hP => ?_⟩
  refine (S.regulator_le_of_cover hρ hr hk P hP).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ hb ?_)
  rw [← Q.finrank_eq]
  exact (Fintype.card_subtype_le _).trans (card_place_le L)

/-- **Lemma 16**, in the form used for Lemma 17: at least `c · Reg_L` points of `ι → ℝ`,
pairwise farther than `r` apart modulo `lg U^1`. -/
theorem exists_separated_lg (k : Type) [Field k] [NumberField k] {r : ℝ} (hr : 0 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L] [_root_.Algebra k L] (Q : Quad k L)
      (ι : Type) [Fintype ι] (S : Split Q ι),
      ∃ P : Finset (ι → ℝ), Separated (S.lgGroup : Set (ι → ℝ)) r P ∧
        c * regulator L ≤ P.card := by
  obtain ⟨C, hC, h⟩ := exists_regulator_bound k hr
  refine ⟨C⁻¹, inv_pos.2 hC, fun L _ _ _ Q ι _ S => ?_⟩
  rw [inv_mul_eq_div]
  exact exists_separated_card S.lgGroup hr hC (h L Q ι S)

/-- The kernel of `lg` on `U^1` has order bounded in terms of the degree of `k`. -/
theorem card_ker_lg_le {Q : Quad k L} {ι : Type} (S : Split Q ι) :
    Nat.card {u : Q.U1 // S.lg (u : (𝓞 L)ˣ) = 0} ≤
      2 * finrank ℚ k * (2 * finrank ℚ k + 1).factorial := by
  rw [← Q.finrank_eq]
  refine le_trans ?_ (torsionOrder_le L)
  exact Nat.card_le_card_of_injective
    (fun u => (⟨u.1.1, S.mem_torsion_of_lg u.1.2 u.2⟩ : torsion L))
    fun u v h => Subtype.ext (Subtype.ext (congrArg (fun z : torsion L => z.1) h))

end

end QuaternionKernel.Orbital
