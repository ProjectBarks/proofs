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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.Mod.Core
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 20(b) over `ℤ/v^n` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace LayerExclusion.Mod

open Finset

section Mul

variable {R : Type*} [CommRing R]

/-- `g` or `g⁻¹`. -/
def msg (g : Rˣ) (a : Bool) : Rˣ := if a then g⁻¹ else g

/-- The action of the torus element `(d₀, d₀⁻¹, d₁, d₁⁻¹, d₂, d₂⁻¹)`. -/
def tact (d : Fin 3 → Rˣ) (x : UMat R) : UMat R :=
  fun a p b => (msg (d 0) a * (msg (d (pl p)) b)⁻¹ : Rˣ) * x a p b

/-- The action of `ε`, which is the scalar `eᵢ` on the `i`-th plane. -/
def epsAct (e : Fin 3 → Rˣ) (x : UMat R) : UMat R :=
  fun a p b => (e 0 * (e (pl p))⁻¹ : Rˣ) * x a p b

/-- The action of `c`: swap the two lines in each plane and rescale. -/
def invAct (κ : UMat Rˣ) (x : UMat R) : UMat R := fun a p b => κ a p b * x (!a) p (!b)

/-- The four points `x`, `c x`, `ε x`, `c ε x`. -/
def quadM (κ : UMat Rˣ) (e : Fin 3 → Rˣ) (i : Bool × Bool) (x : UMat R) : UMat R :=
  let y := if i.2 then epsAct e x else x
  if i.1 then invAct κ y else y

/-- The point `z³ (d x)`. -/
def pt (d : Fin 3 → Rˣ) (x : UMat R) (z : Rˣ) : UMat R := fun a p b => (z : R) ^ 3 * tact d x a p b

/-- `y` lies in the orbit of `x` under the powers of `t`. -/
def InOrb (t : Fin 3 → Rˣ) (x y : UMat R) : Prop := ∃ k : ℕ, tact (t ^ k) x = y

/-- The underlying matrix of a point with unit entries. -/
def val (x : UMat (Additive Rˣ)) : UMat R := fun a p b => ((x a p b).toMul : R)

theorem val_inj : Function.Injective (val (R := R)) := fun x y h => by
  funext a p b
  exact Additive.toMul.injective (Units.ext (congrFun (congrFun (congrFun h a) p) b))

/-- Additive form of a triple of units. -/
def ad (d : Fin 3 → Rˣ) : Fin 3 → Additive Rˣ := fun i => .ofMul (d i)

/-- Additive form of a matrix of units. -/
def adM (d : UMat Rˣ) : UMat (Additive Rˣ) := fun a p b => .ofMul (d a p b)

theorem ad_pow (d : Fin 3 → Rˣ) (k : ℕ) : ad (d ^ k) = k • ad d := rfl

theorem val_act (d : Fin 3 → Rˣ) (x : UMat (Additive Rˣ)) : val (act (ad d) x) = tact d (val x) := by
  funext a p b
  cases a <;> cases b <;> simp [val, act, sh, sg, tact, msg, ad, sub_eq_add_neg]

theorem val_quad (κ : UMat Rˣ) (e : Fin 3 → Rˣ) (i : Bool × Bool) (x : UMat (Additive Rˣ)) :
    val (quad (adM κ) (ad e) i x) = quadM κ e i (val x) := by
  obtain ⟨_ | _, _ | _⟩ := i <;> funext a p b <;>
    simp [val, quad, quadM, cact, eact, psh, sh, epsAct, invAct, ad, adM, sub_eq_add_neg]

end Mul

variable {v n : ℕ} [hv : Fact v.Prime]

theorem dvd_pow' {v n : ℕ} (hn : 1 ≤ n) : v ∣ v ^ n := dvd_pow_self v (by omega)

/-- Reduction modulo `v`. -/
def redv (v : ℕ) {n : ℕ} (hn : 1 ≤ n) : ZMod (v ^ n) →+* ZMod v := ZMod.castHom (dvd_pow' hn) _

theorem isUnit_of_redv (hn : 1 ≤ n) {x : ZMod (v ^ n)} (hx : redv v hn x ≠ 0) : IsUnit x := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
  rw [ZMod.isUnit_iff_coprime]
  exact ((hv.out.coprime_iff_not_dvd.2 hx).symm).pow_right _

theorem redv_ne_zero (hn : 1 ≤ n) {x : ZMod (v ^ n)} (hx : IsUnit x) : redv v hn x ≠ 0 :=
  (hx.map (redv v hn)).ne_zero

theorem two_ne_zero' (h2 : 2 < v) : (2 : ZMod v) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod v) = 0 := by exact_mod_cast h
  exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 this)) (by omega)

theorem three_ne_zero' (h3 : 3 < v) : (3 : ZMod v) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod v) = 0 := by exact_mod_cast h
  exact absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff _ _).1 this)) (by omega)

theorem one_ne_neg_one (h2 : 2 < v) : (1 : ZMod v) ≠ -1 := fun h =>
  two_ne_zero' h2 (by linear_combination h)

theorem sq_eq_one (h2 : 2 < v) (hn : 1 ≤ n) {s : ZMod (v ^ n)} (hs : s * s = 1) :
    s = 1 ∨ s = -1 := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  by_cases h1 : redv v hn s = 1
  · left
    have hu : IsUnit (s + 1) := isUnit_of_redv hn (by
      rw [map_add, h1, map_one, one_add_one_eq_two]; exact two_ne_zero' h2)
    exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 h)
  · right
    have hu : IsUnit (s - 1) := isUnit_of_redv hn (by rwa [map_sub, map_one, Ne, sub_eq_zero])
    exact eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.1 h)

theorem cube_inj (h3 : 3 < v) (hn : 1 ≤ n) {x y : ZMod (v ^ n)} (hx : redv v hn x = 1)
    (hy : redv v hn y = 1) (h : x ^ 3 = y ^ 3) : x = y := by
  have hu : IsUnit (x ^ 2 + x * y + y ^ 2) := isUnit_of_redv hn (by
    simp only [map_add, map_mul, map_pow, hx, hy]
    convert three_ne_zero' h3 using 1; norm_num)
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 (by linear_combination h))

/-- Reduction of units modulo `v`, written additively. -/
def redA (hn : 1 ≤ n) : Additive (ZMod (v ^ n))ˣ →+ Additive (ZMod v)ˣ :=
  (Units.map (redv v hn).toMonoidHom).toAdditive

theorem redA_val (hn : 1 ≤ n) (u : (ZMod (v ^ n))ˣ) :
    (((redA hn (.ofMul u)).toMul : (ZMod v)ˣ) : ZMod v) = redv v hn u := rfl

/-- The principal unit `1 + v j`. -/
noncomputable def pu (hn : 1 ≤ n) (j : ℕ) : (ZMod (v ^ n))ˣ :=
  (isUnit_of_redv hn (x := ((1 + v * j : ℕ) : ZMod (v ^ n))) (by simp)).unit

theorem pu_val (hn : 1 ≤ n) (j : ℕ) : (pu (v := v) hn j : ZMod (v ^ n)) = ((1 + v * j : ℕ) : _) := rfl

/-- **Lemma 20(b).** Let `x` have unit entries. There are a torus element `d` and a set `S` of
at least `v^(n-1)/16` units `z ≡ 1 mod v` such that for the points `y_z = z³ (d x)` the orbit
under `t` has `|⟨t⟩|` elements and all the orbits of the points `quadM κ e i y_z` are distinct. -/
theorem exists_quads (hv' : 30 ≤ v) (hn : 1 ≤ n) (t e : Fin 3 → (ZMod (v ^ n))ˣ)
    (κ : UMat (ZMod (v ^ n))ˣ)
    (ht : ∀ k : ℕ, ¬ ∀ i, redv v hn (t i) ^ k = -1)
    (he : redv v hn (e 1) ^ 2 ≠ redv v hn (e 2) ^ 2)
    (x : UMat (ZMod (v ^ n))) (hx : ∀ a p b, IsUnit (x a p b)) :
    ∃ (d : Fin 3 → (ZMod (v ^ n))ˣ) (S : Finset (ZMod (v ^ n))ˣ),
      v ^ (n - 1) ≤ 16 * S.card ∧ (∀ z ∈ S, redv v hn (z : ZMod (v ^ n)) = 1) ∧
      (∀ z ∈ S, ∀ k : ℕ, tact (t ^ k) (pt d x z) = pt d x z → t ^ k = 1) ∧
      ∀ z ∈ S, ∀ z' ∈ S, ∀ i j : Bool × Bool, (z, i) ≠ (z', j) →
        ¬ InOrb t (quadM κ e i (pt d x z)) (quadM κ e j (pt d x z')) := by
  classical
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  have H : Hyp (redA hn) (.ofMul (-1)) (ad t) (ad e) := by
    refine ⟨fun s hs => ?_, fun h => ?_, fun k hk => ht k fun i => ?_, fun h => he ?_⟩
    · have hs' : ((s.toMul : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) * s.toMul = 1 := by
        have := congrArg (fun s : Additive (ZMod (v ^ n))ˣ => ((s.toMul : _) : ZMod (v ^ n))) hs
        simpa [sq] using this
      rcases sq_eq_one (by omega) hn hs' with h | h
      · exact Or.inl (Additive.toMul.injective (Units.ext h))
      · exact Or.inr (Additive.toMul.injective (Units.ext h))
    · have := congrArg (fun s : Additive (ZMod v)ˣ => ((s.toMul : (ZMod v)ˣ) : ZMod v)) h
      exact one_ne_neg_one (v := v) (by omega) (by simpa [redA_val] using this.symm)
    · have := congrArg (fun s : Additive (ZMod v)ˣ => ((s.toMul : (ZMod v)ˣ) : ZMod v)) (hk i)
      simpa [redA, ad] using this
    · have := congrArg (fun s : Additive (ZMod v)ˣ => ((s.toMul : (ZMod v)ˣ) : ZMod v)) h
      simpa [redA, ad] using this
  let X : UMat (Additive (ZMod (v ^ n))ˣ) := adM fun a p b => (hx a p b).unit
  have hX : val X = x := rfl
  have hcardF : Fintype.card (Additive (ZMod v)ˣ) = v - 1 := by
    rw [Fintype.card_additive, ZMod.card_units]
  obtain ⟨d, hd⟩ := exists_sep (red := redA hn) (m := v - 1)
    (fun f => ⟨.ofMul (ZMod.unitsMap_surjective (dvd_pow' hn) f.toMul).choose,
      congrArg Additive.ofMul (ZMod.unitsMap_surjective (dvd_pow' hn) f.toMul).choose_spec⟩)
    (by omega) (fun f => by rw [← hcardF]; exact card_nsmul_eq_zero)
    (fun c S hS => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp
      refine le_trans ?_ (IsCyclic.card_pow_eq_one_le (α := (ZMod v)ˣ) (n := 8) (by norm_num))
      refine card_le_card_of_injOn (fun u => (u - s).toMul) (fun u hu => ?_)
        (fun u _ w _ h => sub_left_injective (Additive.toMul.injective h))
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [← toMul_nsmul, show 8 • (u - s) = 0 by rw [nsmul_sub, hS u hu, hS s hs, sub_self]]; rfl)
    (by
      rw [hcardF]
      have : 512 < (v - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ v by omega)]
      calc 512 * (v - 1) < (v - 1) ^ 2 * (v - 1) := Nat.mul_lt_mul_of_pos_right this (by omega)
        _ = _ := by ring) (ad t) (adM κ) X
  let W : Finset (Additive (ZMod (v ^ n))ˣ) := (range (v ^ (n - 1))).image fun j => .ofMul (pu hn j)
  have hW : W.card = v ^ (n - 1) := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have h := congrArg (fun s : Additive (ZMod (v ^ n))ˣ => ((s.toMul : _) : ZMod (v ^ n))) hij
    simp only [toMul_ofMul, pu_val, ZMod.natCast_eq_natCast_iff] at h
    have hlt : ∀ i ∈ range (v ^ (n - 1)), 1 + v * i < v ^ n := fun i hi => by
      rw [mem_range] at hi
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hi
      rw [pow_succ']
      nlinarith
    have := h.eq_of_lt_of_lt (hlt i hi) (hlt j hj)
    exact Nat.eq_of_mul_eq_mul_left hv.out.pos (by omega)
  have hW1 : ∀ w ∈ W, redv v hn ((w.toMul : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) = 1 := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    simp [pu_val]
  obtain ⟨S, hS, hSc, hfree, hdis⟩ := H.exists_family hd W
    (fun w hw => Additive.toMul.injective (Units.ext (hW1 w hw)))
    (fun w hw w' hw' h => Additive.toMul.injective (Units.ext (cube_inj (by omega) hn
      (hW1 w hw) (hW1 w' hw') (by
        simpa using congrArg (fun s : Additive (ZMod (v ^ n))ˣ =>
          ((s.toMul : (ZMod (v ^ n))ˣ) : ZMod (v ^ n))) h))))
  have hy : ∀ w : Additive (ZMod (v ^ n))ˣ, val (sc (3 • w) (act d X)) =
      fun a p b => ((w.toMul : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) ^ 3 *
        tact (fun i => (d i).toMul) x a p b := fun w => by
    rw [← hX, ← val_act]; rfl
  refine ⟨fun i => (d i).toMul, S.map Additive.toMul.toEmbedding, by simpa [← hW] using hSc,
    ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact hW1 w (hS hw)
  · intro z hz k hk
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact hfree w hw k (val_inj (by rw [← ad_pow, val_act, hy]; exact hk))
  · intro z hz z' hz' i j hne ⟨k, hk⟩
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hz'
    refine hdis w hw w' hw' i j (fun h => hne (by cases h; rfl)) ⟨k, val_inj ?_⟩
    rw [← ad_pow, val_act, val_quad, val_quad, hy, hy]; exact hk

end LayerExclusion.Mod
end
