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

public import ThinPart.OrbitGeom.TVol3
public import ThinPart.OrbitGeom.TSum
public import ThinPart.OrbitGeom.TAvg

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G X Y W : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y] [MulAction G W] [Fintype W]

variable (G) in
/-- Stability of a lattice. -/
abbrev Stb (Z : AddSubgroup (X → ℤ)) : Prop := (pact G X ℤ).Stable Z

/-- The action on integer vectors. -/
abbrev ga (g : G) (z : X → ℤ) : X → ℤ := pact G X ℤ g z

theorem ga_mul (g h : G) (z : X → ℤ) : ga (g * h) z = ga g (ga h z) := Act.mul_app _ g h z
theorem ga_one (z : X → ℤ) : ga (1 : G) z = z := Act.one_app _ z
theorem ga_ga_inv (g : G) (z : X → ℤ) : ga g (ga g⁻¹ z) = z := Act.app_inv _ g z
theorem ga_inv_ga (g : G) (z : X → ℤ) : ga g⁻¹ (ga g z) = z := Act.inv_app _ g z

theorem nsmul_inj' {n : ℕ} (hn : n ≠ 0) {x y : X → ℤ} (h : n • x = n • y) : x = y :=
  nsmul_cancel' hn h

theorem eq_zero_of_nsmul' {n : ℕ} (hn : n ≠ 0) {x : X → ℤ} (h : n • x = 0) : x = 0 :=
  nsmul_inj' hn (h.trans (smul_zero n).symm)

/-- The rank of a lattice. -/
abbrev rk (Z : AddSubgroup (X → ℤ)) : ℕ := finrank ℤ Z

theorem rk_le {S T : AddSubgroup (X → ℤ)} (h : S ≤ T) : rk S ≤ rk T :=
  LinearMap.finrank_le_finrank_of_injective (f := (inclusion h).toIntLinearMap)
    (inclusion_injective h)

theorem rk_eq_of_idx {S T : AddSubgroup (X → ℤ)} (h : S ≤ T) (h0 : S.relIndex T ≠ 0) :
    rk S = rk T := by
  have : S.IsFiniteRelIndex T := ⟨h0⟩
  have : IsTorsionFree ℤ T := inferInstanceAs (IsTorsionFree ℤ T.toIntSubmodule)
  exact finrank_eq_of_isFiniteRelIndex h

theorem rk_map {S : AddSubgroup (X → ℤ)} (f : (X → ℤ) →+ (Y → ℤ))
    (hf : ∀ x ∈ S, f x = 0 → x = 0) : rk (S.map f) = rk S :=
  (mapE f S hf).symm.toIntLinearEquiv.finrank_eq

theorem idx_ne_zero' {S T : AddSubgroup (X → ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x ∈ T, n • x ∈ S) : S.relIndex T ≠ 0 := relIndex_ne_zero_of_nsmul hn h

theorem rk_pos {S : AddSubgroup (X → ℤ)} (h : S ≠ ⊥) : 0 < rk S := by
  obtain ⟨⟨x, hx⟩, hx0⟩ := ne_bot_iff_exists_ne_zero.1 h
  exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hx⟩, hx0⟩

theorem rk_bot : rk (⊥ : AddSubgroup (X → ℤ)) = 0 := finrank_zero_of_subsingleton

/-- A common denominator. -/
theorem exists_common {S T : AddSubgroup (X → ℤ)}
    (h : ∀ x ∈ T, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S) : S.relIndex T ≠ 0 := by
  choose n hn hx using fun i => h _ (bas T i).2
  refine idx_ne_zero' (n := ∏ i, n i) (Finset.prod_ne_zero_iff.2 fun i _ => hn i) fun x hxT => ?_
  have : x = ∑ i, (bas T).repr ⟨x, hxT⟩ i • (bas T i : X → ℤ) := by
    have := congrArg Subtype.val ((bas T).sum_repr ⟨x, hxT⟩)
    rw [val_finsetSum] at this; exact this.symm
  rw [this, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [smul_comm, hm, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hx i) _) _

/-- The saturation of `S` inside `T`. -/
def sat (S T : AddSubgroup (X → ℤ)) : AddSubgroup (X → ℤ) where
  carrier := {x | x ∈ T ∧ ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S}
  zero_mem' := ⟨zero_mem _, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, n, hn, hx'⟩ ⟨hy, m, hm, hy'⟩
    refine ⟨add_mem hx hy, n * m, mul_ne_zero hn hm, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem hx' _)
      (by rw [mul_smul]; exact nsmul_mem hy' _)
  neg_mem' := by
    rintro x ⟨hx, n, hn, hx'⟩
    exact ⟨neg_mem hx, n, hn, by rw [smul_neg]; exact neg_mem hx'⟩

theorem sat_le (S T : AddSubgroup (X → ℤ)) : sat S T ≤ T := fun _ h => h.1
theorem le_sat {S T : AddSubgroup (X → ℤ)} (h : S ≤ T) : S ≤ sat S T :=
  fun x hx => ⟨h hx, 1, one_ne_zero, by rwa [one_smul]⟩
theorem idx_sat (S T : AddSubgroup (X → ℤ)) : S.relIndex (sat S T) ≠ 0 :=
  exists_common fun _ hx => hx.2
theorem mem_sat_of {S T : AddSubgroup (X → ℤ)} {x : X → ℤ} (hx : x ∈ T) {n : ℕ} (hn : n ≠ 0)
    (h : n • x ∈ sat S T) : x ∈ sat S T := by
  obtain ⟨-, m, hm, h⟩ := h
  exact ⟨hx, m * n, mul_ne_zero hm hn, by rwa [mul_smul]⟩
theorem stb_sat {S T : AddSubgroup (X → ℤ)} (hS : Stb G S) (hT : Stb G T) : Stb G (sat S T) := by
  rintro g x ⟨hx, n, hn, h⟩
  exact ⟨hT g x hx, n, hn, by rw [← map_nsmul]; exact hS g _ h⟩

theorem stb_inf {S T : AddSubgroup (X → ℤ)} (hS : Stb G S) (hT : Stb G T) : Stb G (S ⊓ T) :=
  fun g x hx => ⟨hS g x hx.1, hT g x hx.2⟩

theorem stb_sup {S T : AddSubgroup (X → ℤ)} (hS : Stb G S) (hT : Stb G T) : Stb G (S ⊔ T) := by
  intro g x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  rw [map_add]; exact add_mem_sup (hS g y hy) (hT g z hz)

theorem LHom.stb_map {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hf : LHom G Z f)
    (hZ : Stb G Z) : Stb G (Z.map f) := by
  rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hZ g z hz, hf g z hz⟩

theorem LHom.mono {Z Z' : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hf : LHom G Z f)
    (h : Z' ≤ Z) : LHom G Z' f := fun g z hz => hf g z (h hz)

theorem LHom.comp {Z : AddSubgroup (X → ℤ)} {Z' : AddSubgroup (Y → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)}
    {f' : (Y → ℤ) →+ (W → ℤ)} (hf' : LHom G Z' f') (hf : LHom G Z f) (h : ∀ z ∈ Z, f z ∈ Z') :
    LHom G Z (f'.comp f) := fun g z hz => by
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hf g z hz, hf' g _ (h z hz)]

theorem LHom.stb_ker {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hf : LHom G Z f)
    (hZ : Stb G Z) : Stb G (Z ⊓ f.ker) := fun g z hz =>
  ⟨hZ g z hz.1, show f _ = 0 by rw [hf g z hz.1, show f z = 0 from hz.2, map_zero]⟩

/-- `f` is injective on `Z`. -/
def InjOn' (Z : AddSubgroup (X → ℤ)) {A : Type} [AddCommGroup A] (f : (X → ℤ) →+ A) : Prop :=
  ∀ z ∈ Z, f z = 0 → z = 0

theorem InjOn'.eq {Z : AddSubgroup (X → ℤ)} {A : Type} [AddCommGroup A] {f : (X → ℤ) →+ A}
    (hf : InjOn' Z f) {x y : X → ℤ} (hx : x ∈ Z) (hy : y ∈ Z) (e : f x = f y) : x = y :=
  sub_eq_zero.1 (hf _ (sub_mem hx hy) (by rw [map_sub, e, sub_self]))

theorem sum_app {A B κ : Type} [AddCommGroup A] [AddCommGroup B] (s : Finset κ) (f : κ → A →+ B)
    (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidHom.add_apply, ih]

variable (G) in
/-- Averaging a homomorphism. -/
def avg (f : (X → ℤ) →+ (Y → ℤ)) : (X → ℤ) →+ (Y → ℤ) :=
  ∑ g : G, ((pact G Y ℤ).op g).comp (f.comp ((pact G X ℤ).op g⁻¹))

theorem avg_app (f : (X → ℤ) →+ (Y → ℤ)) (z : X → ℤ) :
    avg G f z = ∑ g : G, ga g (f (ga g⁻¹ z)) := sum_app _ _ _

theorem lhom_avg (f : (X → ℤ) →+ (Y → ℤ)) (Z : AddSubgroup (X → ℤ)) : LHom G Z (avg G f) :=
  fun h z _ => by
    change avg G f (ga h z) = ga h (avg G f z)
    rw [avg_app, avg_app, show ga h (∑ g : G, ga g (f (ga g⁻¹ z))) = _ from map_sum ((pact G Y ℤ).op h) _ _]
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
    rw [Equiv.coe_mulLeft, ga_mul, mul_inv_rev, ga_mul g⁻¹, ga_inv_ga]; rfl

theorem avg_mem {f : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)} {Z' : AddSubgroup (Y → ℤ)}
    (hZ : Stb G Z) (hZ' : Stb G Z') (h : ∀ z ∈ Z, f z ∈ Z') {z : X → ℤ} (hz : z ∈ Z) :
    avg G f z ∈ Z' := by
  rw [avg_app]; exact sum_mem fun g _ => hZ' g _ (h _ (hZ _ _ hz))

theorem avg_of_lhom {f : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z)
    (h : LHom G Z f) {z : X → ℤ} (hz : z ∈ Z) : avg G f z = Fintype.card G • f z := by
  rw [avg_app, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ga g (f (ga g⁻¹ z)) = _
  rw [show ga g (f (ga g⁻¹ z)) = f (ga g (ga g⁻¹ z)) from (h g _ (hZ _ _ hz)).symm,
    ga_ga_inv]

/-- An equivariant quasi-retraction. -/
theorem exists_qproj {S : AddSubgroup (X → ℤ)} (hS : Stb G S) :
    ∃ (n : ℕ) (p : (X → ℤ) →+ (X → ℤ)), n ≠ 0 ∧ LHom G ⊤ p ∧ (∀ x, p x ∈ S) ∧
      ∀ x ∈ S, p x = n • x := by
  obtain ⟨n, r, hn, h1, h2⟩ := exists_qret S
  refine ⟨Fintype.card G * n, avg G r, mul_ne_zero Fintype.card_ne_zero hn, lhom_avg r _,
    fun x => avg_mem (Z := ⊤) (fun _ _ _ => trivial) hS (fun z _ => h1 z) trivial, fun x hx => ?_⟩
  have : LHom G S r := fun g z hz => by rw [h2 _ (hS g z hz), h2 z hz, map_nsmul]
  rw [avg_of_lhom hS this hx, h2 x hx, mul_smul]

/-- A quasi-inverse of an injective equivariant map. -/
theorem exists_qinv {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hZ : Stb G Z)
    (hf : LHom G Z f) (hi : InjOn' Z f) :
    ∃ (n : ℕ) (b : (Y → ℤ) →+ (X → ℤ)), n ≠ 0 ∧ LHom G ⊤ b ∧ (∀ y, b y ∈ Z) ∧
      ∀ z ∈ Z, b (f z) = n • z := by
  obtain ⟨n, r, hn, h1, h2⟩ := exists_qret (Z.map f)
  let b : (Y → ℤ) →+ (X → ℤ) :=
    Z.subtype.comp ((mapE f Z hi).symm.toAddMonoidHom.comp (r.codRestrict _ h1))
  have hb : ∀ y, b y ∈ Z := fun y => Subtype.prop _
  have fb : ∀ y, f (b y) = r y := fun y =>
    congrArg Subtype.val ((mapE f Z hi).apply_symm_apply ⟨r y, h1 y⟩)
  have bf : ∀ z ∈ Z, b (f z) = n • z := fun z hz =>
    hi.eq (hb _) (nsmul_mem hz n) (by rw [fb, h2 _ ⟨z, hz, rfl⟩, map_nsmul])
  refine ⟨Fintype.card G * n, avg G b, mul_ne_zero Fintype.card_ne_zero hn, lhom_avg b _,
    fun x => avg_mem (Z := ⊤) (fun _ _ _ => trivial) hZ (fun z _ => hb z) trivial, fun x hx => ?_⟩
  have : LHom G (Z.map f) b := by
    rintro g _ ⟨z, hz, rfl⟩
    rw [← hf g z hz, bf _ (hZ g z hz), bf z hz, map_nsmul]
  rw [avg_of_lhom (hf.stb_map hZ) this ⟨x, hx, rfl⟩, bf x hx, mul_smul]

theorem exists_iso {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hZ : Stb G Z)
    (hf : LHom G Z f) (hi : InjOn' Z f) : ∃ n, n ≠ 0 ∧ ∃ I : Iso G Z (Z.map f) n, I.f = f := by
  obtain ⟨n, b, hn, hb, h1, h2⟩ := exists_qinv hZ hf hi
  exact ⟨n, hn, ⟨f, b, hf, hb.mono le_top, fun z hz => ⟨z, hz, rfl⟩, fun y _ => h1 y, h2, by
    rintro _ ⟨z, hz, rfl⟩; rw [h2 z hz, map_nsmul]⟩, rfl⟩

end

end OrbitGeom.Tor
