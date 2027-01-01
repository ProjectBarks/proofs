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
public import DegreeSixKernel.KernelCore.Loc.Elem
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Simplicity of the elementary group modulo its centre, by Iwasawa's criterion -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Loc

open Matrix TauCeti
open scoped commutatorElement

noncomputable section
/-- Iwasawa's criterion, for subgroups of an ambient group. -/
theorem commutator_le_of_iwasawa {G : Type} [Group G] (E N R : Subgroup G)
    (hN : ∀ g ∈ E, ∀ m ∈ N, g * m * g⁻¹ ∈ N) (hNE : N ≤ E)
    (hR : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a)
    (hgen : ∀ H : Subgroup G, (∀ g ∈ E, ∀ r ∈ R, r ∈ E → g * r * g⁻¹ ∈ H) → E ≤ H)
    (htr : ∀ g ∈ E, ∃ m ∈ N, ∀ r ∈ R, (m⁻¹ * g) * r * (m⁻¹ * g)⁻¹ ∈ R) :
    ⁅E, E⁆ ≤ N := by
  let N' := N.subgroupOf E
  let R' := R.subgroupOf E
  have : N'.Normal := ⟨fun m hm g ↦ hN g g.2 m hm⟩
  have : IsMulCommutative R' := ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (hR _ a.2 _ b.2))⟩⟩
  have htop : N' ⊔ R' = ⊤ := by
    have hle : E ≤ (N' ⊔ R').map E.subtype := by
      refine hgen _ fun g hg r hr hrE ↦ ?_
      obtain ⟨m, hm, h⟩ := htr g hg
      let g' : E := ⟨g, hg⟩
      let r' : E := ⟨r, hrE⟩
      let m' : E := ⟨m, hNE hm⟩
      refine ⟨g' * r' * g'⁻¹, ?_, rfl⟩
      have hm' : m' ∈ N' ⊔ R' := Subgroup.mem_sup_left hm
      have hr' : (m'⁻¹ * g') * r' * (m'⁻¹ * g')⁻¹ ∈ N' ⊔ R' :=
        (le_sup_right : R' ≤ N' ⊔ R') (h r hr)
      have := mul_mem (mul_mem hm' hr') (inv_mem hm')

      have e : m' * ((m'⁻¹ * g') * r' * (m'⁻¹ * g')⁻¹) * m'⁻¹ = g' * r' * g'⁻¹ := by group
      rwa [e] at this
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨y, hy, e⟩ := hle x.2
    rwa [Subtype.ext e] at hy
  have := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top htop
  rw [← Subgroup.map_subtype_commutator]
  rintro _ ⟨x, hx, rfl⟩
  exact this hx

variable {n A : Type} [Fintype n] [DecidableEq n] [DivisionRing A]

/-! ## Lines -/

/-- `w` lies on the line through `v`. -/
def On (v w : n → A) : Prop := ∃ c : A, w = rs v c

theorem On.refl (v : n → A) : On v v := ⟨1, by ext; simp⟩

theorem On.trans {u v w : n → A} (h1 : On u v) (h2 : On v w) : On u w := by
  obtain ⟨c, rfl⟩ := h1; obtain ⟨d, rfl⟩ := h2
  exact ⟨c * d, by ext; simp [mul_assoc]⟩

theorem On.map (g : GL n A) {v w : n → A} (h : On v w) : On (mv g v) (mv g w) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c, mv_rs _ _ _⟩

theorem on_mv_iff (g : GL n A) {v w : n → A} : On (mv g v) (mv g w) ↔ On v w :=
  ⟨fun h ↦ by simpa using h.map g⁻¹, On.map g⟩

theorem On.symm {v w : n → A} (h : On v w) (hw : w ≠ 0) : On w v := by
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; exact hw (by ext; simp)
  exact ⟨c⁻¹, by ext; simp [hc]⟩

theorem On.add {u v w : n → A} (h1 : On u v) (h2 : On u w) : On u (v + w) := by
  obtain ⟨c, rfl⟩ := h1; obtain ⟨d, rfl⟩ := h2
  exact ⟨c + d, by ext; simp [mul_add]⟩

theorem On.neg {u v : n → A} (h : On u v) : On u (-v) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨-c, by ext; simp⟩

theorem on_ev {k : n} {w : n → A} : On (ev k) w ↔ ∀ i, i ≠ k → w i = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ i hi; simp [hi]
  · exact fun h ↦ ⟨w k, by ext i; by_cases hi : i = k <;> simp [hi, h]⟩

theorem ev_ne (k : n) : (ev k : n → A) ≠ 0 := by simp

theorem mv_rs_fix {g : GL n A} {v w : n → A} (hg : mv g v = v) (h : On v w) : mv g w = w := by
  obtain ⟨c, rfl⟩ := h; rw [mv_rs, hg]

/-! ## The unipotent radical attached to a line -/

/-- Elements fixing `v` and acting trivially modulo the line through `v`. -/
def rad (v : n → A) : Subgroup (GL n A) where
  carrier := {g | mv g v = v ∧ ∀ w, On v (mv g w - w)}
  one_mem' := ⟨mv_one _, fun w ↦ ⟨0, by ext; simp⟩⟩
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨by rw [mv_mul, h1, g1], fun w ↦ ?_⟩
    rw [mv_mul, ← sub_add_sub_cancel _ (mv h w)]
    exact (g2 _).add (h2 w)
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    refine ⟨mv_inj g (by rw [mv_mv_inv, g1]), fun w ↦ ?_⟩
    have := (g2 (mv g⁻¹ w)).neg
    rwa [mv_mv_inv, neg_sub] at this

theorem rad_comm {v : n → A} {g h : GL n A} (hg : g ∈ rad v) (hh : h ∈ rad v) : g * h = h * g := by
  obtain ⟨g1, g2⟩ := hg; obtain ⟨h1, h2⟩ := hh
  refine Units.ext (ext_iff_mulVec.2 fun w ↦ ?_)
  change mv (g * h) w = mv (h * g) w
  have e1 : mv g (mv h w) = mv h w - w + mv g w := by
    rw [← mv_rs_fix g1 (h2 w), ← mv_add, sub_add_cancel]
  have e2 : mv h (mv g w) = mv g w - w + mv h w := by
    rw [← mv_rs_fix h1 (g2 w), ← mv_add, sub_add_cancel]
  rw [mv_mul, mv_mul, e1, e2]; abel

theorem conj_mem_rad {v u : n → A} {g x : GL n A} (h : On u (mv g v)) (hv : v ≠ 0)
    (hx : x ∈ rad v) : g * x * g⁻¹ ∈ rad u := by
  obtain ⟨x1, x2⟩ := hx
  have h' : On (mv g v) u := h.symm (mv_ne_zero g hv)
  refine ⟨?_, fun w ↦ ?_⟩
  · have : mv (g * x * g⁻¹) (mv g v) = mv g v := by simp [x1]
    exact mv_rs_fix this h'
  · have := (h.trans ((x2 (mv g⁻¹ w)).map g))
    rw [mv_sub, mv_mv_inv] at this
    rwa [mv_mul, mv_mul]

theorem tv_mem_rad {i j : n} (h : i ≠ j) (c : A) : transvectionUnit h c ∈ rad (ev i) := by
  refine ⟨by ext r; rw [mv_tv]; simp [h.symm], fun w ↦ on_ev.2 fun r hr ↦ ?_⟩
  simp [mv_tv, hr]

/-! ## Transitivity -/

theorem exists_to_ev (k : n) {v : n → A} (hv : v ≠ 0) : ∃ g ∈ El n A, On (ev k) (mv g v) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨g, hg, -, h, -⟩ := exists_align k hj
  exact ⟨g, hg, on_ev.2 h⟩

theorem exists_pair {k l : n} (hkl : k ≠ l) {v w : n → A} (hv : v ≠ 0) (hw : ¬ On v w) :
    ∃ g ∈ El n A, On (ev k) (mv g v) ∧ On (ev l) (mv g w) := by
  obtain ⟨g, hg, hgv⟩ := exists_to_ev k hv
  obtain ⟨j, hjk, hj⟩ : ∃ j, j ≠ k ∧ mv g w j ≠ 0 := by
    by_contra! H
    exact hw ((on_mv_iff g).1 ((hgv.symm (mv_ne_zero g hv)).trans (on_ev.2 H)))
  obtain ⟨s, hs, -, h2, h3⟩ := exists_align l hj
  refine ⟨s * g, mul_mem hs hg, ?_, by rw [mv_mul]; exact on_ev.2 h2⟩
  have := hgv.map s
  rwa [h3 k hkl hjk.symm, ← mv_mul] at this

theorem on_inv_mv {g h : GL n A} {u v w : n → A} (hw : w ≠ 0) (h1 : On u (mv g v))
    (h2 : On u (mv h w)) : On w (mv (h⁻¹ * g) v) := by
  have := ((h2.symm (mv_ne_zero h hw)).trans h1).map h⁻¹
  rwa [mv_inv_mv, ← mv_mul] at this

theorem exists_move (k : n) {v w : n → A} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ El n A, On w (mv g v) := by
  obtain ⟨g, hg, h1⟩ := exists_to_ev k hv
  obtain ⟨h, hh, h2⟩ := exists_to_ev k hw
  exact ⟨_, mul_mem (inv_mem hh) hg, on_inv_mv hw h1 h2⟩

theorem exists_move₂ {k l : n} (hkl : k ≠ l) {v w u : n → A} (hv : v ≠ 0) (hw : ¬ On v w)
    (hu : ¬ On v u) : ∃ g ∈ El n A, On v (mv g v) ∧ On u (mv g w) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_pair hkl hv hw
  obtain ⟨h, hh, h3, h4⟩ := exists_pair hkl hv hu
  have hu0 : u ≠ 0 := by rintro rfl; exact hu ⟨0, by ext; simp⟩
  exact ⟨_, mul_mem (inv_mem hh) hg, on_inv_mv hv h1 h3, on_inv_mv hu0 h2 h4⟩

/-! ## The kernel of the action on lines -/

theorem commute_of_on {k l : n} (hkl : k ≠ l) {g : GL n A} (h : ∀ v, On v (mv g v))
    (x : GL n A) : x * g = g * x := by
  choose c hc using fun i : n ↦ h (ev i)
  have hg : ∀ w r, mv g w r = c r * w r := fun w r ↦ by
    rw [mv_apply, Finset.sum_eq_single r (fun j _ hj ↦ by simp [hc, hj.symm]) (by simp), hc]
    simp
  obtain ⟨d, hd⟩ := h fun _ ↦ 1
  have hcd : ∀ r, c r = d := fun r ↦ by simpa [hg] using congrFun hd r
  have hcen : ∀ a, d * a = a * d := fun a ↦ by
    obtain ⟨e, he⟩ := h fun r ↦ if r = k then a else 1
    have e1 := congrFun he l
    have e2 := congrFun he k
    simp [hg, hcd, hkl.symm] at e1 e2
    rw [e2, e1]
  refine gl_ext fun w r ↦ ?_
  have : ∀ w, mv g w = rs w d := fun w ↦ by ext i; rw [hg, hcd, hcen, rs_apply]
  rw [mv_mul, mv_mul, this, this, mv_rs]

/-! ## Simplicity -/

/-- Every transvection is a commutator of elementary matrices. -/
theorem comm_el_self [CharZero A] : ⁅El n A, El n A⁆ = El n A := by
  refine le_antisymm (Subgroup.commutator_le.2 fun a ha b hb ↦ ?_)
    (elementarySubgroup_le_iff.2 fun i j h c ↦ ?_)
  · rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  let a : Aˣ := Units.mk0 2 two_ne_zero
  have ha : (a : A) = 2 := rfl
  let d : A := c * (3 : A)⁻¹
  have hd : c = d + d + d := by
    have : d * 3 = c := inv_mul_cancel_right₀ three_ne_zero c
    rw [← this, show (3 : A) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
  have e1 : dg i a * dg j a⁻¹ * transvectionUnit h d =
      transvectionUnit h c * transvectionUnit h d * (dg i a * dg j a⁻¹) := by
    refine gl_ext fun w r ↦ ?_
    have e2 : ∀ x y : A, x * (((a⁻¹ : Aˣ) : A) * y) + x * (((a⁻¹ : Aˣ) : A) * y) = x * y :=
      fun x y ↦ by rw [← mul_add, ← two_mul, ← ha, a.mul_inv_cancel_left]
    simp only [mv_mul, mv_dg, mv_tv, h, h.symm, ite_true, ite_false]
    by_cases hr : r = i
    · subst hr
      simp only [ite_true, ite_false, h, hd, add_mul]
      rw [← e2 d, ha, two_mul, two_mul]
      abel
    · simp only [hr, ite_false]
  have e : ⁅dg i a * dg j a⁻¹, transvectionUnit h d⁆ = transvectionUnit h c := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, e1, mul_inv_cancel_right]
  rw [← e]
  exact Subgroup.commutator_mem_commutator (dg_mul_dg_mem h a) (tv_mem h _)

theorem commutator_el [CharZero A] : commutator (El n A) = ⊤ := by
  apply Subgroup.map_injective (El n A).subtype_injective
  rw [Subgroup.map_subtype_commutator, comm_el_self,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem exists_ne_ne (hn : 2 ≤ Fintype.card n) : ∃ k l : n, k ≠ l := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact exists_pair_ne n

theorem on_inv {g : GL n A} {v w : n → A} (hv : v ≠ 0) (h : On w (mv g v)) : On v (mv g⁻¹ w) := by
  simpa using (h.symm (mv_ne_zero g hv)).map g⁻¹

theorem on_conj {g m : GL n A} {v w : n → A} (hv : v ≠ 0) (h1 : On v (mv g v))
    (h2 : On w (mv g (mv m v))) : On w (mv (g * m * g⁻¹) v) := by
  rw [mv_mul, mv_mul]
  exact h2.trans (((on_inv hv h1).map m).map g)

theorem on_mul_inv {g h : GL n A} {v u w : n → A} (hv : v ≠ 0) (h1 : On u (mv g v))
    (h2 : On w (mv h v)) : On w (mv (h * g⁻¹) u) := by
  rw [mv_mul]; exact h2.trans ((on_inv hv h1).map h)

theorem on_inv_mul {g h : GL n A} {v w : n → A} (hv : v ≠ 0) (h1 : On (mv g w) (mv h v)) :
    On v (mv (h⁻¹ * g) w) := by
  rw [mv_mul]; exact on_inv hv h1

theorem conj_mem_rad' {v u : n → A} {g x : GL n A} (hu : u ≠ 0) (h : On v (mv g u))
    (hx : x ∈ rad v) : g⁻¹ * x * g⁻¹⁻¹ ∈ rad u := conj_mem_rad (on_inv hu h)
      (fun e ↦ by
        obtain ⟨c, hc⟩ := h
        exact mv_ne_zero g hu (by rw [hc, e]; ext; simp)) hx

/-- A subgroup normalized by `El` that moves some line is transitive on lines. -/
theorem exists_reach {k l : n} (hkl : k ≠ l) (N : Subgroup (GL n A))
    (hN : ∀ g ∈ El n A, ∀ m ∈ N, g * m * g⁻¹ ∈ N) {m : GL n A} (hm : m ∈ N) {v : n → A}
    (hv : ¬ On v (mv m v)) {w : n → A} (hw : w ≠ 0) : ∃ m' ∈ N, On w (mv m' (ev k)) := by
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (by rw [mv_zero]; exact On.refl _)
  have reach : ∀ w : n → A, w ≠ 0 → ∃ m' ∈ N, On w (mv m' v) := by
    intro w hw
    by_cases hvw : On v w
    · exact ⟨1, one_mem _, by rw [mv_one]; exact hvw.symm hw⟩
    obtain ⟨g, hg, h1, h2⟩ := exists_move₂ hkl hv0 hv hvw
    exact ⟨_, hN g hg m hm, on_conj hv0 h1 h2⟩
  obtain ⟨m₁, hm₁, h₁⟩ := reach (ev k) (ev_ne k)
  obtain ⟨m₂, hm₂, h₂⟩ := reach w hw
  exact ⟨_, mul_mem hm₂ (inv_mem hm₁), on_mul_inv hv0 h₁ h₂⟩

theorem exists_conj_tv (k : n) {i j : n} (hij : i ≠ j) (c : A) :
    ∃ g ∈ El n A, g⁻¹ * transvectionUnit hij c * g⁻¹⁻¹ ∈ rad (ev k) := by
  obtain ⟨g, hg, hgi⟩ := exists_move (A := A) k (ev_ne k) (ev_ne i)
  exact ⟨g, hg, conj_mem_rad' (ev_ne k) hgi (tv_mem_rad hij c)⟩

/-- A subgroup of `El` normalized by `El` is central or everything. -/
theorem el_simple_aux [CharZero A] (hn : 2 ≤ Fintype.card n) (N : Subgroup (GL n A)) (hNE : N ≤ El n A)
    (hN : ∀ g ∈ El n A, ∀ m ∈ N, g * m * g⁻¹ ∈ N) :
    (∀ m ∈ N, ∀ x : GL n A, x * m = m * x) ∨ El n A ≤ N := by
  obtain ⟨k, l, hkl⟩ := exists_ne_ne hn
  by_cases hall : ∀ m ∈ N, ∀ v, On v (mv m v)
  · exact Or.inl fun m hm ↦ commute_of_on hkl (hall m hm)
  right
  push Not at hall
  obtain ⟨m, hm, v, hv⟩ := hall
  have hk0 : (ev k : n → A) ≠ 0 := ev_ne k
  rw [← show ⁅El n A, El n A⁆ = El n A from comm_el_self]
  refine commutator_le_of_iwasawa (El n A) N (rad (ev k)) hN hNE (fun a ha b hb ↦ rad_comm ha hb)
    (fun H hH ↦ elementarySubgroup_le_iff.2 fun i j hij c ↦ ?_) fun g _ ↦ ?_
  · obtain ⟨g, hg, hr⟩ := exists_conj_tv k hij c
    have := hH g hg _ hr (mul_mem (mul_mem (inv_mem hg) (tv_mem hij c)) (inv_mem (inv_mem hg)))
    have e : g * (g⁻¹ * transvectionUnit hij c * g⁻¹⁻¹) * g⁻¹ = transvectionUnit hij c := by group
    rwa [e] at this
  · obtain ⟨m', hm', h⟩ := exists_reach hkl N hN hm hv (mv_ne_zero g hk0)
    exact ⟨m', hm', fun r hr ↦ conj_mem_rad (on_inv_mul hk0 h) hk0 hr⟩

/-- A normal subgroup of the elementary group is central or everything. -/
theorem el_simple [CharZero A] (hn : 2 ≤ Fintype.card n) (N : Subgroup (El n A)) [hN : N.Normal] :
    N ≤ Subgroup.center (El n A) ∨ N = ⊤ := by
  rcases el_simple_aux hn (N.map (El n A).subtype) (Subgroup.map_subtype_le N)
    (by rintro g hg _ ⟨x, hx, rfl⟩; exact ⟨_, hN.conj_mem x hx ⟨g, hg⟩, rfl⟩) with h | h
  · exact Or.inl fun m hm ↦ Subgroup.mem_center_iff.2 fun x ↦ Subtype.ext (h m ⟨m, hm, rfl⟩ x)
  · refine Or.inr (eq_top_iff.2 fun x _ ↦ ?_)
    obtain ⟨y, hy, e⟩ := h x.2
    rwa [Subtype.ext e] at hy

theorem tv_pow {i j : n} (h : i ≠ j) (c : A) (e : ℕ) :
    transvectionUnit h c ^ e = transvectionUnit h (e * c) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ih, ← transvectionUnit_add, Nat.cast_succ, add_mul, one_mul]

theorem tv_notMem_center {i j : n} (h : i ≠ j) {c : A} (hc : c ≠ 0)
    (hmem : transvectionUnit h c ∈ El n A) :
    (⟨_, hmem⟩ : El n A) ∉ Subgroup.center (El n A) := fun H ↦ by
  have := congrArg (fun x : El n A ↦ mv (x : GL n A) (ev j) j)
    (Subgroup.mem_center_iff.1 H ⟨_, tv_mem h.symm 1⟩)
  simp [mv_tv, h, h.symm, hc] at this

theorem tv_pow_notMem_center [CharZero A] {i j : n} (h : i ≠ j) {c : A} (hc : c ≠ 0) {e : ℕ}
    (he : e ≠ 0) : (⟨_, tv_mem h c⟩ : El n A) ^ e ∉ Subgroup.center (El n A) := by
  have : (⟨_, tv_mem h c⟩ : El n A) ^ e = ⟨_, tv_mem h (e * c)⟩ := Subtype.ext (tv_pow h c e)
  rw [this]
  exact tv_notMem_center h (mul_ne_zero (Nat.cast_ne_zero.2 he) hc) _

theorem el_eq_top_of_finiteIndex [CharZero A] (hn : 2 ≤ Fintype.card n) (H : Subgroup (El n A))
    [H.FiniteIndex] : H = ⊤ := by
  obtain ⟨k, l, hkl⟩ := exists_ne_ne hn
  rcases el_simple hn H.normalCore with h | h
  · obtain ⟨e, he, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore)) ⟨_, tv_mem hkl (1 : A)⟩
    exact absurd (h hmem) (tv_pow_notMem_center hkl one_ne_zero he.ne')
  · exact top_unique (h ▸ H.normalCore_le)

end

end KernelCore.Loc
end
