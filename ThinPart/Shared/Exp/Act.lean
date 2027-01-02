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

public import ThinPart.Shared.Exp.Grp

@[expose] public section

set_option linter.all false

/-!
# Action on lattices

Elements of `offG` preserve a lattice and an order off `v` and are deep on a finite set of
primes. At `v` we study the endomorphisms of the localized lattice and their truncated
exponentials.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith Shared.Tor Shared.Torus NumberField

noncomputable section

section Coord
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]

/-- Coordinates of vectors. -/
abbrev φv : Vec D k →ₗ[k] Fin D → k := LinearMap.id

/-- Coordinates of matrices. -/
def φm : Mat D k →ₗ[k] Fin D × Fin D → k where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dc_φv {w : Pm L} {i : ℤ} {x : Vec D k} : Dc φv w i x ↔ Dv w i (upv L x) := Iff.rfl

theorem dc_φm {w : Pm L} {i : ℤ} {A : Mat D k} :
    Dc φm w i A ↔ Dm w i (A.map (algebraMap k L)) :=
  ⟨fun h a b => h (a, b), fun h p => h p.1 p.2⟩

variable (L) in
theorem exists_cpv {M : Submodule (𝓞 k) (Vec D k)} (h : IsLattice M) :
    ∃ B q, Cp M φv L B q := exists_cp L h.1 h.2 LevelTheory.Ad.bas LevelTheory.Ad.expand

variable (L) in
theorem exists_cpm {O : Submodule (𝓞 k) (Mat D k)} (hfg : O.FG)
    (hsp : Submodule.span k (O : Set (Mat D k)) = ⊤) : ∃ B q, Cp O φm L B q :=
  exists_cp L hfg hsp (fun p => single p.1 p.2 1) fun A => by
    conv_rhs => rw [matrix_eq_sum_single A]
    rw [Fintype.sum_prod_type]; simp; rfl

theorem upv_mulVec (A : Mat D k) (x : Vec D k) :
    upv L (A *ᵥ x) = A.map (algebraMap k L) *ᵥ upv L x := (map_mulVec' _ _ _).symm

theorem upv_smul' (r : k) (x : Vec D k) : upv L (r • x) = algebraMap k L r • upv L x :=
  comp_smul' _ _ _

theorem map_smul'' (r : k) (A : Mat D k) :
    (r • A).map (algebraMap k L) = algebraMap k L r • A.map (algebraMap k L) :=
  Matrix.map_smul' _ _ _ (map_mul _)

theorem map_sub'' (A B : Mat D k) :
    (A - B).map (algebraMap k L) = A.map (algebraMap k L) - B.map (algebraMap k L) :=
  Matrix.map_sub _ (map_sub _) _ _

theorem ad_upv (c : Bracket D k) (x : Vec D k) :
    ad (c.map (algebraMap k L)) (upv L x) = (ad c x).map (algebraMap k L) := ad_map _ _

end Coord

/-! ### Consequences of the comparison -/

section Cp
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]
  {M : Submodule (𝓞 k) (Vec D k)} {O : Submodule (𝓞 k) (Mat D k)} {B q : ℕ}

/-- The power `p ^ e` of the residue characteristic. -/
def sc (v : Pm k) (e : ℤ) : k := (rc v : k) ^ e

theorem sc_ne (v : Pm k) (e : ℤ) : sc v e ≠ 0 := zpow_ne_zero _ (rc_ne v)

theorem sc_add (v : Pm k) (e e' : ℤ) : sc v (e + e') = sc v e * sc v e' :=
  zpow_add₀ (rc_ne v) _ _

theorem sc_nat (v : Pm k) (n : ℕ) : sc v n = (rc v : k) ^ n := zpow_natCast _ _

theorem ord_sc (w : Pm L) (e : ℤ) :
    ord w (algebraMap k L (sc (und k w) e)) = e * ord w (rc w : L) := by
  rw [sc, map_zpow₀, map_natCast, rc_und, ord_zpow (rc_ne w)]

theorem dv_sc {w : Pm L} {i e : ℤ} {x : Vec D k} :
    Dv w i (upv L (sc (und k w) e • x)) ↔ Dv w (i - e * ord w (rc w : L)) (upv L x) := by
  rw [← dc_φv, ← dc_φv, dc_smul_iff (sc_ne _ _), ord_sc]

variable (C : Cp M φv L B q)

include C

theorem Cp.le' {w : Pm L} {x : Vec D k} (h : x ∈ loc M (und k w)) : Dv w (-q) (upv L x) :=
  C.le w x h

theorem Cp.ge' {w : Pm L} {x : Vec D k} (h : Dv w q (upv L x)) : x ∈ loc M (und k w) :=
  C.ge w x h

/-- Deep matrices carry `M` into `v ^ j M`. -/
theorem Cp.pw_of {w : Pm L} {j : ℕ} {A : Mat D k}
    (hA : Dm w (2 * q + j * ord w (rc w : L)) (A.map (algebraMap k L))) {x : Vec D k}
    (hx : x ∈ loc M (und k w)) : A *ᵥ x ∈ pw M (und k w) j := by
  have h1 : sc (und k w) (-j) • A *ᵥ x ∈ loc M (und k w) := C.ge' (by
    rw [dv_sc, upv_mulVec]; exact hA.mulVec' (C.le' hx) (by linarith))
  have := rc_smul_mem_pw j h1
  rwa [← sc_nat, smul_smul, ← sc_add, add_neg_cancel, sc, zpow_zero, one_smul] at this

/-- A primitive multiple. -/
theorem Cp.exists_prim {w : Pm L} {x : Vec D k} {a : Fin D} (ha : upv L x a ≠ 0)
    (hx : Dv w (ord w (upv L x a)) (upv L x)) :
    ∃ e : ℤ, sc (und k w) e • x ∈ loc M (und k w) ∧
      sc (und k w) (e - 1) • x ∉ loc M (und k w) := by
  classical
  set d := ord w (upv L x a)
  have ho := ord_rc_pos w
  obtain ⟨o, hoo⟩ : ∃ o, ord w (rc w : L) = o := ⟨_, rfl⟩
  rw [hoo] at ho
  have up : ∀ e : ℤ, q ≤ d + e * o → sc (und k w) e • x ∈ loc M (und k w) := fun e h =>
    C.ge' (dv_sc.2 (hx.mono (by rw [hoo]; omega)))
  have dn : ∀ e : ℤ, sc (und k w) e • x ∈ loc M (und k w) → -q ≤ d + e * o := fun e h => by
    have := (dp_iff ha).1 (dv_sc.1 (C.le' h) a); rw [hoo] at this; omega
  have key : ∀ e : ℤ, 0 ≤ e → e ≤ e * o := fun e h => le_mul_of_one_le_right h ho
  set e₀ : ℤ := -(|d| + q + 1)
  have h0 : sc (und k w) e₀ • x ∉ loc M (und k w) := fun h => by
    have h1 := dn e₀ h
    have h2 := key (|d| + q + 1) (by positivity)
    have := le_abs_self d
    have : e₀ * o = -((|d| + q + 1) * o) := neg_mul _ _
    omega
  have hex : ∃ n : ℕ, sc (und k w) (e₀ + n) • x ∈ loc M (und k w) := by
    refine ⟨(2 * |d| + 2 * q + 1).toNat, up _ ?_⟩
    rw [Int.toNat_of_nonneg (by positivity)]
    have := key (|d| + q) (by positivity)
    have := neg_abs_le d
    rw [show e₀ + (2 * |d| + 2 * q + 1) = |d| + q by simp only [e₀]; ring]
    omega
  have hn := Nat.find_spec hex
  obtain ⟨n, hn'⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    rw [e] at hn; simp at hn; exact h0 hn
  rw [hn'] at hn
  refine ⟨_, hn, ?_⟩
  have := Nat.find_min hex (m := n) (by omega)
  rwa [show e₀ + ((n + 1 : ℕ) : ℤ) - 1 = e₀ + n by push_cast; ring]

omit C

/-! ### Off `v` -/

variable {c : Bracket D k} {v : Pm k} {B' Q : ℕ} {g : (Mat D k)ˣ}

theorem pres_v (C : Cp M φv L B q) (hB : B ∣ B') (hQ : 2 * q ≤ Q) (hg : g ∈ offG L c v B' Q)
    {w : Pm L} (hw : und k w ≠ v) {x : Vec D k} (hx : x ∈ loc M (und k w)) :
    (g : Mat D k) *ᵥ x ∈ loc M (und k w) := by
  by_cases h : rc w ∣ B
  · have h1 : ((g : Mat D k) - 1) *ᵥ x ∈ loc M (und k w) := C.ge' (by
      rw [upv_mulVec, map_sub_one]
      exact (cg_of_offG hg hw (h.trans hB)).mulVec' (C.le' hx) (by omega))
    rw [sub_mulVec, one_mulVec] at h1
    simpa using add_mem h1 hx
  · rw [C.good w h, dc_φv, upv_mulVec]
    exact (ig_of_offG hg hw).1.mulVec' ((C.good w h x).1 hx) (by omega)

theorem pres_m (C : Cp O φm L B q) (hB : B ∣ B') (hQ : 2 * q ≤ Q) (hg : g ∈ offG L c v B' Q)
    {w : Pm L} (hw : und k w ≠ v) {X : Mat D k} (hx : X ∈ loc O (und k w)) :
    cju g X ∈ loc O (und k w) := by
  by_cases h : rc w ∣ B
  · have h1 := cg_of_offG hg hw (h.trans hB)
    have h2 := h1.inv (by omega)
    have h3 := dc_φm.1 (C.le w X hx)
    have h4 : cju g X - X ∈ loc O (und k w) := C.ge w _ (dc_φm.2 (by
      rw [map_sub'', cju_map]
      have h5 := (h1.mul' (h3.mul' (h2.dm (by omega)) (add_zero _).le) (l := q) (by omega)).add
        (h3.mul' h2 (l := q) (by omega))
      convert h5 using 1
      rw [cju]; noncomm_ring))
    simpa using add_mem h4 hx
  · rw [C.good w h, dc_φm, cju_map]
    exact dm_cju (ig_of_offG hg hw) (dc_φm.1 ((C.good w h X).1 hx))

end Cp

/-! ### Endomorphisms of the localized lattice -/

section End
variable {D : ℕ} {k : Type} [Field k] [NumberField k] (M : Submodule (𝓞 k) (Vec D k))
  (v : Pm k)

/-- `A` carries `M_v` into `v ^ j M_v`. -/
def Em (j : ℕ) (A : Mat D k) : Prop := ∀ x ∈ loc M v, A *ᵥ x ∈ pw M v j

variable {M v} {j j' : ℕ} {A A' : Mat D k}

theorem em_of (h : ∀ x ∈ M, A *ᵥ x ∈ pw M v j) : Em M v j A := fun _ hx =>
  map_mem_loc (toLin' A) h hx

theorem Em.agree (h : Em M v j (A - A')) : AgreeAt M v j A A' := fun _ hx => h _ (mem_loc_of_mem hx)

theorem em_zero : Em M v j 0 := fun _ _ => by rw [zero_mulVec]; exact zero_mem _

theorem Em.add (h : Em M v j A) (h' : Em M v j A') : Em M v j (A + A') := fun x hx => by
  rw [add_mulVec]; exact add_mem (h x hx) (h' x hx)

theorem Em.sub (h : Em M v j A) (h' : Em M v j A') : Em M v j (A - A') := fun x hx => by
  rw [sub_mulVec]; exact sub_mem (h x hx) (h' x hx)

theorem Em.neg (h : Em M v j A) : Em M v j (-A) := fun x hx => by
  rw [neg_mulVec]; exact neg_mem (h x hx)

theorem Em.trans {A'' : Mat D k} (h : Em M v j (A - A')) (h' : Em M v j (A' - A'')) :
    Em M v j (A - A'') := by simpa using h.add h'

theorem Em.comm (h : Em M v j (A - A')) : Em M v j (A' - A) := by
  simpa using h.neg

theorem Em.le (h : Em M v j A) : Em M v 0 A := fun x hx => by
  rw [pw_zero]; exact pw_le j (h x hx)

theorem Em.of_add (h : Em M v j (A - A')) (h' : Em M v 0 A') : Em M v 0 A := by
  simpa using h.le.add h'

theorem Em.mul (h : Em M v j A) (h' : Em M v 0 A') : Em M v j (A * A') := fun x hx => by
  rw [← mulVec_mulVec]; exact h _ (by simpa only [pw_zero] using h' x hx)

theorem em_one : Em M v 0 (1 : Mat D k) := fun x hx => by rwa [one_mulVec, pw_zero]

theorem Em.pow (h : Em M v 0 A) (n : ℕ) : Em M v 0 (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact em_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Em.smul (h : Em M v j A) {r : k} (hr : Dp v 0 r) : Em M v j (r • A) := fun x hx => by
  rw [smul_mulVec]; exact smul_mem_loc' hr (h x hx)

theorem em_sum {ι : Type} (s : Finset ι) {f : ι → Mat D k} (h : ∀ i ∈ s, Em M v j (f i)) :
    Em M v j (∑ i ∈ s, f i) := sum_induction f _ (fun _ _ => Em.add) em_zero h

theorem dp_fact {i : ℕ} (hi : i < rc v) : Dp v 0 ((i.factorial : k)⁻¹) := by
  have h : ¬ rc v ∣ i.factorial := fun d => absurd ((rc_prime v).dvd_factorial.1 d) (by omega)
  have h0 : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  rw [dp_iff (inv_ne_zero h0), ord_inv h0, ord_nat_eq_zero h]; rfl

theorem Em.expT (h : Em M v 0 A) (hD : D < rc v) : Em M v 0 (expT A) :=
  em_sum _ fun i hi => (h.pow i).smul (dp_fact ((mem_range.1 hi).trans hD))

theorem em_ad {c : Bracket D k} (hbr : ∀ y ∈ M, ∀ z ∈ M, br c y z ∈ M) {x : Vec D k}
    (hx : x ∈ M) : Em M v 0 (ad c x) := em_of fun y hy => by
  rw [pw_zero, ad_mulVec]; exact mem_loc_of_mem (hbr x hx y hy)

end End

/-! ### Exponentials -/

section Exp
variable {D : ℕ} {F F' : Type} [Field F] [Field F']

theorem expT_map (f : F →+* F') (A : Mat D F) : (expT A).map f = expT (A.map f) := by
  change f.mapMatrix _ = _
  rw [expT, expT, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((i.factorial : F)⁻¹ • A ^ i).map f = _
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_inv₀, map_natCast, Matrix.map_pow]

theorem nilExp_eq_expT {A : Mat D F} (h : A ^ D = 0) : nilExp A = expT A := by
  rw [nilExp, sum_range_succ, h, smul_zero, add_zero]; rfl

variable [NumberField F] {w : Pm F}

/-- Continuity of the exponential uniformly in a scalar of depth `0`. -/
theorem exists_expT_sub (w : Pm F) (hD : D < rc w) (A : Mat D F) (K : ℤ) :
    ∃ K' : ℤ, ∀ B, Dm w K' (B - A) → Dm w K (B ^ D - A ^ D) ∧
      ∀ t : F, Dp w 0 t → Dm w K (expT (t • B) - expT (t • A)) := by
  choose K' hK' using fun i : ℕ => (ct_id (w := w)).pow i A K
  refine ⟨∑ i ∈ range (D + 1), |K' i|, fun B hB => ?_⟩
  have h : ∀ i ≤ D, Dm w K (B ^ i - A ^ i) := fun i hi => hK' i B (hB.mono
    ((le_abs_self _).trans (single_le_sum (f := fun i => |K' i|) (fun _ _ => abs_nonneg _)
      (mem_range.2 (by omega)))))
  refine ⟨h D le_rfl, fun t ht => ?_⟩
  rw [expT, expT, ← sum_sub_distrib]
  refine dm_sum _ fun i hi => ?_
  rw [← smul_sub, _root_.smul_pow, _root_.smul_pow, ← smul_sub]
  exact Dm.smul' (dp_fact ((mem_range.1 hi).trans hD))
    (Dm.smul' ((ht.pow i).mono (j := 0) (by simp)) (h i (mem_range.1 hi).le) (l := K) (by omega))
    (by omega)

end Exp

end

end Shared.Exp
