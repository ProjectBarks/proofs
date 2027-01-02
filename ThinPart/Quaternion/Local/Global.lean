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

public import ThinPart.Quaternion.Local.Adic
public import ThinPart.Quaternion.Local.Shallow

@[expose] public section

set_option linter.all false

/-!
# Congruence criteria for local squares

Criteria, phrased on the number field `k` itself, for an element of `k` to be a square in the
completion `k_v`, and for an element of `SL₂(O_v)` with trace in `k` to be shallow.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

open IsDedekindDomain HeightOneSpectrum NumberField
open scoped WithZero
open WithZero (exp log)

section Abstract

variable {F : Type} [Field F] [LField F]

theorem ord_nonneg_two : 0 ≤ ord (2 : F) := (sm_iff two_ne_zero).1 Sm.two

theorem vl_lt_iff_sm {x y : F} (hy : y ≠ 0) : vl x < vl y ↔ Sm (ord y + 1) x := by
  by_cases hx : x = 0
  · simp [hx, zero_lt_iff, vl_ne_zero hy]
  · rw [← not_le, vl_le_vl hy hx, sm_iff hx]; omega

/-- **Local square criterion**, every residue characteristic: if `d ≡ y²` modulo `4 d ϖ`,
then `d` is a square. -/
theorem exists_sqrt_of_vl_lt {d y : F} (h : vl (d - y ^ 2) < vl (4 * d)) :
    ∃ z : F, z ^ 2 = d := by
  have h4 : (4 : F) * d ≠ 0 := fun e => by simp [e] at h
  have hd : d ≠ 0 := right_ne_zero_of_mul h4
  have h4' : (4 : F) ≠ 0 := left_ne_zero_of_mul h4
  have o4 : ord (4 * d) = 2 * ord (2 : F) + ord d := by
    rw [ord_mul h4' hd, show (4 : F) = 2 ^ 2 by norm_num, ord_pow]; simp
  have h2 := ord_nonneg_two (F := F)
  rw [vl_lt_iff_sm h4, o4] at h
  have hy : y ≠ 0 := by
    rintro rfl
    exact not_sm_ord_succ hd (by simpa using h.mono (k := ord d + 1) (by omega))
  have hy2 : ord (y ^ 2) = ord d := by
    have hc : Sm (ord d + 1) (y ^ 2 - d) := sm_symm (h.mono (by omega))
    exact ord_eq_of_sm ((sm_congr (hc.mono (by omega))).2 (sm_ord d))
      fun H => not_sm_ord_succ hd ((sm_congr hc).1 H)
  rw [ord_pow] at hy2
  push_cast at hy2
  obtain ⟨z, hz, -⟩ := exists_sqrt_near (d := d) hy (by
    rw [ord_mul two_ne_zero hy]; exact sm_symm (h.mono (by omega)))
  exact ⟨z, hz⟩

/-- Being a square is locally constant away from `0`. -/
theorem exists_sqrt_congr {d d' : F} (h : vl (d' - d) < vl (4 * d)) (hd : ∃ z : F, z ^ 2 = d) :
    ∃ z : F, z ^ 2 = d' := by
  obtain ⟨z, rfl⟩ := hd
  have h4 : (4 : F) * z ^ 2 ≠ 0 := fun e => by simp [e] at h
  have hz : z ≠ 0 := fun e => by simp [e] at h
  have h4' : (4 : F) ≠ 0 := left_ne_zero_of_mul h4
  refine (exists_sqrt_near (d := d') hz ?_).imp fun _ => And.left
  rw [vl_lt_iff_sm h4, ord_mul h4' (right_ne_zero_of_mul h4),
    show (4 : F) = 2 ^ 2 by norm_num, ord_pow, ord_pow] at h
  rw [ord_mul two_ne_zero hz]
  push_cast at h
  exact sm_symm (h.mono (by omega))

end Abstract

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

theorem exists_int_sm {x : v.adicCompletion k} (hx : Sm 0 x) (n : ℕ) :
    ∃ a : 𝓞 k, Sm n (emb v (a : k) - x) := exists_int_near v hx.le_one n

/-- Every element of `k_v` is approximated by elements of `k`. -/
theorem exists_near (x : v.adicCompletion k) (n : ℤ) : ∃ y : k, Sm n (emb v y - x) := by
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ (-n) :=
    zpow_pos (zero_lt_one.trans (one_lt_nm v)) _
  obtain ⟨y, hy⟩ := (denseRange_algebraMap (K := k) v).exists_dist_lt x hpos
  change dist x (emb v y) < _ at hy
  rw [dist_comm, dist_eq_norm] at hy
  exact ⟨y, (sm_iff_norm v).2 hy.le⟩

/-! ### Odd places: residues modulo `v` -/

/-- `b` is a square modulo `v`. -/
def ResSq (b : 𝓞 k) : Prop := ∃ x : 𝓞 k, x * x - b ∈ v.asIdeal

/-- `x` is a unit at `v` whose residue is a square. -/
def UnitSq (x : k) : Prop :=
  ∃ a d : 𝓞 k, a ∉ v.asIdeal ∧ d ∉ v.asIdeal ∧ x * d = a ∧ ResSq v (a * d)

theorem resSq_iff (b : 𝓞 k) : ResSq v b ↔ IsSquare (red (emb v (b : k))) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨red (emb v (x : k)), ?_⟩
    rw [← red_mul (sm_zero_emb_int v x) (sm_zero_emb_int v x), eq_comm,
      red_eq_iff ((sm_zero_emb_int v x).mul (sm_zero_emb_int v x)) (sm_zero_emb_int v b)]
    simpa using (sm_one_emb_int v).2 hx
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := exists_int_sm v (sm_lift s) 1
    refine ⟨x, (sm_one_emb_int v).1 ?_⟩
    have hx0 := sm_zero_emb_int v x
    have e : red (emb v (x : k)) = s := by
      rw [← red_lift s]; exact (red_eq_iff hx0 (sm_lift s)).2 hx
    have := (red_eq_iff (hx0.mul hx0) (sm_zero_emb_int v b)).1 (by rw [red_mul hx0 hx0, e, hs])
    simpa using this

theorem exists_sqrt_int_iff (hv : (2 : 𝓞 k) ∉ v.asIdeal) {b : 𝓞 k} (hb : b ∉ v.asIdeal) :
    (∃ z : v.adicCompletion k, z ^ 2 = emb v (b : k)) ↔ ResSq v b := by
  rw [resSq_iff, exists_sqrt_iff ((rc_ne_two_iff v).2 hv) ((vl_emb_int_eq_one v).2 hb)]

theorem unitSq_iff_of_eq (hv : (2 : 𝓞 k) ∉ v.asIdeal) {x : k} {a d : 𝓞 k} (ha : a ∉ v.asIdeal)
    (hd : d ∉ v.asIdeal) (hx : x * d = a) :
    (∃ z : v.adicCompletion k, z ^ 2 = emb v x) ↔ ResSq v (a * d) := by
  have had : a * d ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hd
  rw [← exists_sqrt_int_iff v hv had]
  have hd0 : emb v (d : k) ≠ 0 := ne_zero_of_unit ((vl_emb_int_eq_one v).2 hd)
  have e : emb v ((a * d : 𝓞 k) : k) = emb v x * emb v (d : k) ^ 2 := by
    rw [show ((a * d : 𝓞 k) : k) = (a : k) * d by simp, ← hx, map_mul, map_mul]; ring
  rw [e]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z * emb v (d : k), by rw [mul_pow, hz]⟩
  · rintro ⟨z, hz⟩; exact ⟨z / emb v (d : k), by rw [div_pow, hz]; field_simp⟩

theorem vl_emb_of_eq {x : k} {a d : 𝓞 k} (hd : d ∉ v.asIdeal) (hx : x * d = a) :
    vl (emb v x) = vl (emb v (a : k)) := by
  rw [← hx, map_mul, map_mul, (vl_emb_int_eq_one v).2 hd, mul_one]

/-- At an odd place, `UnitSq v x` says that `x` is a unit square in `k_v`. -/
theorem unitSq_iff (hv : (2 : 𝓞 k) ∉ v.asIdeal) (x : k) :
    UnitSq v x ↔ vl (emb v x) = 1 ∧ ∃ z : v.adicCompletion k, z ^ 2 = emb v x := by
  constructor
  · rintro ⟨a, d, ha, hd, hx, hs⟩
    exact ⟨(vl_emb_of_eq v hd hx).trans ((vl_emb_int_eq_one v).2 ha),
      (unitSq_iff_of_eq v hv ha hd hx).2 hs⟩
  · rintro ⟨hu, hs⟩
    obtain ⟨a, ⟨d, hd⟩, hx⟩ := v.exists_primeCompl_mul_eq_of_integer x
      (by rw [← val_emb]; exact hu.le)
    have hd' : d ∉ v.asIdeal := hd
    have hx' : x * d = a := hx
    have ha : a ∉ v.asIdeal := (vl_emb_int_eq_one v).1 ((vl_emb_of_eq v hd' hx').symm.trans hu)
    exact ⟨a, d, ha, hd', hx', (unitSq_iff_of_eq v hv ha hd' hx').1 hs⟩

theorem isSquare_iff_exists_sqrt {R : Type*} [Monoid R] (x : R) :
    IsSquare x ↔ ∃ z : R, z ^ 2 = x :=
  ⟨fun ⟨z, hz⟩ => ⟨z, by rw [hz, sq]⟩, fun ⟨z, hz⟩ => ⟨z, by rw [← hz, sq]⟩⟩

/-- At an odd place, an element of `K` with trace `t ∈ k` is shallow iff `UnitSq v (t² - 4)`. -/
theorem shal_iff_unitSq (hv : (2 : 𝓞 k) ∉ v.asIdeal) {g : G (v.adicCompletion k)}
    (hg : g ∈ K _) {t : k} (ht : trc g = emb v t) : Shal g ↔ UnitSq v (t ^ 2 - 4) := by
  rw [shal_iff hg, unitSq_iff v hv, ht, map_sub (emb v), map_pow (emb v), map_ofNat (emb v)]

/-! ### All places -/

theorem valuation_lt_iff (d y : k) :
    v.valuation k (d - y ^ 2) < v.valuation k (4 * d) ↔
      vl (emb v d - emb v y ^ 2) < vl (4 * emb v d) := by
  rw [← val_emb, ← val_emb, map_sub, map_pow, map_mul, map_ofNat]; rfl

/-- If `ord_v(d - y²) > ord_v(d) + 2 ord_v(2)`, then `d` is a square in `k_v`. -/
theorem exists_sqrt_of_valuation_lt {d y : k}
    (h : v.valuation k (d - y ^ 2) < v.valuation k (4 * d)) :
    ∃ z : v.adicCompletion k, z ^ 2 = emb v d :=
  exists_sqrt_of_vl_lt (y := emb v y) ((valuation_lt_iff v d y).1 h)

/-- The criterion above is also necessary. -/
theorem exists_sqrt_emb_iff {d : k} (hd : d ≠ 0) :
    (∃ z : v.adicCompletion k, z ^ 2 = emb v d) ↔
      ∃ y : k, v.valuation k (d - y ^ 2) < v.valuation k (4 * d) := by
  refine ⟨?_, fun ⟨y, hy⟩ => exists_sqrt_of_valuation_lt v hy⟩
  rintro ⟨z, hz⟩
  have hd' : emb v d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have hz0 : z ≠ 0 := fun e => hd' (by rw [← hz, e]; simp)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = ord (4 * emb v d) + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := exists_near v z (max (c - ord z) (max c (ord z)))
  refine ⟨y, ?_⟩
  have h4 : (4 : v.adicCompletion k) * emb v d ≠ 0 := mul_ne_zero (by norm_num) hd'
  have key : vl (emb v d - emb v y ^ 2) < vl (4 * emb v d) := by
    rw [vl_lt_iff_sm h4, ← hc, ← hz]
    have e : z ^ 2 - emb v y ^ 2 = -((emb v y - z) * ((emb v y - z) + 2 * z)) := by ring
    rw [e]
    have h1 : Sm (ord z) ((emb v y - z) + 2 * z) :=
      (hy.mono (le_max_of_le_right (le_max_right _ _))).add
        (Sm.two.mul' (sm_ord z) (by omega))
    exact ((hy.mono (le_max_left _ _)).mul' h1 (by omega)).neg
  exact (valuation_lt_iff v d y).2 key

/-- If `y` is prime to `v` and `d ≡ y² mod 4v`, then `d` is a square in `k_v`. -/
theorem exists_sqrt_of_mem_four_mul {d y : 𝓞 k} (hy : y ∉ v.asIdeal)
    (h : d - y ^ 2 ∈ Ideal.span {(4 : 𝓞 k)} * v.asIdeal) :
    ∃ z : v.adicCompletion k, z ^ 2 = emb v (d : k) := by
  obtain ⟨w, hw, e⟩ := Ideal.mem_span_singleton_mul.1 h
  have e' : emb v (d : k) - emb v (y : k) ^ 2 = 4 * emb v (w : k) := by
    have := congrArg ((emb v).comp (algebraMap (𝓞 k) k)) e
    simpa [map_ofNat] using this.symm
  have hy1 := (vl_emb_int_eq_one v).2 hy
  have h4 : Sm 0 (4 : v.adicCompletion k) := by simpa using Sm.natCast (F := v.adicCompletion k) 4
  have hs : Sm 1 (emb v (d : k) - emb v (y : k) ^ 2) := by
    rw [e']; exact h4.mul' ((sm_one_emb_int v).2 hw) (by omega)
  have hd1 := unit_of_sm_sub (unit_pow hy1 2) hs
  refine exists_sqrt_of_vl_lt (y := emb v (y : k)) ?_
  rw [e', map_mul, map_mul, hd1, mul_one]
  have h40 : vl (4 : v.adicCompletion k) ≠ 0 := vl_ne_zero (by norm_num)
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 h40) (sm_one_iff.1 ((sm_one_emb_int v).2 hw))

/-- For `d ≠ 0` there is a depth `n` such that every `d' ≡ d mod v^n` is a square in `k_v`
exactly when `d` is. -/
theorem exists_depth_sqrt_iff {d : k} (hd : d ≠ 0) :
    ∃ n : ℕ, ∀ d' : k, v.valuation k (d' - d) ≤ exp (-(n : ℤ)) →
      ((∃ z : v.adicCompletion k, z ^ 2 = emb v d') ↔
        ∃ z : v.adicCompletion k, z ^ 2 = emb v d) := by
  have h4' : (4 : v.adicCompletion k) ≠ 0 := by norm_num
  have hd' : emb v d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have h4 := mul_ne_zero h4' hd'
  refine ⟨(ord (4 * emb v d) + 1).toNat, fun d' h => ?_⟩
  have hs : Sm (ord (4 * emb v d) + 1) (emb v d' - emb v d) := by
    rw [← map_sub]; exact ((sm_emb v).2 h).mono (Int.self_le_toNat _)
  have hlt := (vl_lt_iff_sm h4).2 hs
  refine ⟨fun H => exists_sqrt_congr ?_ H, exists_sqrt_congr hlt⟩
  have h40 : (0 : ℤ) ≤ ord (4 : v.adicCompletion k) :=
    (sm_iff h4').1 (by simpa using Sm.natCast (F := v.adicCompletion k) 4)
  rw [ord_mul h4' hd'] at hs
  have hc : Sm (ord (emb v d) + 1) (emb v d' - emb v d) := hs.mono (by omega)
  have hn : ¬ Sm (ord (emb v d) + 1) (emb v d') :=
    fun H => not_sm_ord_succ hd' ((sm_congr hc).1 H)
  have ho := ord_eq_of_sm ((sm_congr (hc.mono (by omega))).2 (sm_ord _)) hn
  have e : vl (emb v d') = vl (emb v d) := by
    rw [vl_eq_exp (ne_zero_of_not_sm hn), ho, ← vl_eq_exp hd']
  rwa [Valuation.map_sub_swap, map_mul, e, ← map_mul]

end GapTheory.QF.Local

end
