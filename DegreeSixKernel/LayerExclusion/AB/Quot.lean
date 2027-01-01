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
public import DegreeSixKernel.LayerExclusion.AB.Rep
public import DegreeSixKernel.LayerExclusion.L.InvSet
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Quotients cut out by characters of a normal subgroup, and Lemma 24 in dual form -/

set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open LayerExclusion.L

open Module Submodule

noncomputable section

variable {D : Type} [Group D] {l : ℕ}

section Chars

variable (P : Subgroup D) [P.Normal]

/-- Conjugation on `P`. -/
def cjP (g : D) (a : P) : P := ⟨g * a * g⁻¹, ‹P.Normal›.conj_mem _ a.2 g⟩

variable {P}

@[simp] theorem coe_cjP (g : D) (a : P) : (cjP P g a : D) = g * a * g⁻¹ := rfl

theorem cjP_mul (g : D) (a b : P) : cjP P g (a * b) = cjP P g a * cjP P g b :=
  Subtype.ext (by simp only [coe_cjP, Subgroup.coe_mul]; group)

theorem cjP_cjP (g h : D) (a : P) : cjP P g (cjP P h a) = cjP P (g * h) a :=
  Subtype.ext (by simp only [coe_cjP]; group)

theorem cjP_one (a : P) : cjP P 1 a = a := Subtype.ext (by simp)

variable (l P) in
/-- The characters of `P` vanishing on `O`. -/
def chars (O : Subgroup D) : Submodule (ZMod l) (P → ZMod l) where
  carrier := {f | (∀ a b, f (a * b) = f a + f b) ∧ ∀ a : P, (a : D) ∈ O → f a = 0}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' ha hb := ⟨fun a b => by simp only [Pi.add_apply, ha.1, hb.1]; ring,
    fun a h => by simp [ha.2 a h, hb.2 a h]⟩
  smul_mem' c _ ha := ⟨fun a b => by simp [ha.1, mul_add], fun a h => by simp [ha.2 a h]⟩

/-- `f` is a character of `P`. -/
def IsPC (f : P → ZMod l) : Prop := ∀ a b, f (a * b) = f a + f b

theorem IsPC.one {f : P → ZMod l} (hf : IsPC f) : f 1 = 0 := by simpa using hf 1 1

theorem IsPC.inv {f : P → ZMod l} (hf : IsPC f) (a : P) : f a⁻¹ = -f a := by
  have := hf a a⁻¹
  rw [mul_inv_cancel, hf.one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem IsPC.pow {f : P → ZMod l} (hf : IsPC f) (a : P) (n : ℕ) : f (a ^ n) = n * f a := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

theorem IsPC.conj {f : P → ZMod l} (hf : IsPC f) {g : D} (hg : g ∈ P) (a : P) :
    f (cjP P g a) = f a := by
  rw [show cjP P g a = ⟨g, hg⟩ * a * (⟨g, hg⟩ : P)⁻¹ from rfl, hf, hf, hf.inv]; ring

variable (l P) in
/-- The action of `D` on functions on `P`. -/
def actP [Fact l.Prime] : Representation (ZMod l) D (P → ZMod l) where
  toFun g := LinearMap.funLeft (ZMod l) (ZMod l) (cjP P g⁻¹)
  map_one' := by
    ext f a
    change f (cjP P (1 : D)⁻¹ a) = f a
    rw [inv_one, cjP_one]
  map_mul' g h := by
    ext f a
    change f (cjP P (g * h)⁻¹ a) = f (cjP P h⁻¹ (cjP P g⁻¹ a))
    rw [cjP_cjP, mul_inv_rev]

theorem actP_apply [Fact l.Prime] (g : D) (f : P → ZMod l) (a : P) :
    actP l P g f a = f (cjP P g⁻¹ a) := rfl

theorem actP_mem_chars [Fact l.Prime] {O : Subgroup D} [O.Normal] (g : D) {f : P → ZMod l}
    (hf : f ∈ chars l P O) : actP l P g f ∈ chars l P O :=
  ⟨fun a b => by simp only [actP_apply, cjP_mul, hf.1],
    fun a ha => hf.2 _ (‹O.Normal›.conj_mem _ ha _)⟩

/-- There are finitely many characters vanishing on a subgroup of finite index. -/
theorem finite_chars [Fact l.Prime] {O : Subgroup D} [O.FiniteIndex] :
    Finite (chars l P O) := by
  refine Finite.of_injective (fun (f : chars l P O) (q : P ⧸ O.subgroupOf P) => f.1 q.out)
    fun f g h => Subtype.ext (funext fun a => ?_)
  have key : ∀ f : chars l P O, f.1 a = f.1 (a : P ⧸ O.subgroupOf P).out := fun f => by
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul (O.subgroupOf P) a
    rw [ho, f.2.1, f.2.2 _ o.2, add_zero]
  rw [key f, key g]
  exact congrFun h _

end Chars

/-- A finite space of characters of a normal subgroup `P`, stable under conjugation. -/
structure CQ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] where
  P : Subgroup D
  [normal : P.Normal]
  F : Submodule (ZMod l) (P → ZMod l)
  char : ∀ f ∈ F, IsPC f
  stable : ∀ g, ∀ f ∈ F, actP l P g f ∈ F

attribute [instance] CQ.normal

namespace CQ

variable [Fact l.Prime] (R : CQ l D)

/-- The common kernel. -/
def ker : Subgroup D where
  carrier := {x | ∃ hx : x ∈ R.P, ∀ f ∈ R.F, f ⟨x, hx⟩ = 0}
  one_mem' := ⟨one_mem _, fun f hf => (R.char f hf).one⟩
  mul_mem' := by
    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, fun f hf => (R.char f hf ⟨_, ha⟩ ⟨_, hb⟩).trans (by simp [ha' f hf, hb' f hf])⟩
  inv_mem' := by
    rintro _ ⟨ha, ha'⟩
    exact ⟨inv_mem ha, fun f hf => ((R.char f hf).inv ⟨_, ha⟩).trans (by simp [ha' f hf])⟩

instance : R.ker.Normal := ⟨by
  rintro x ⟨hx, h⟩ g
  refine ⟨R.normal.conj_mem _ hx g, fun f hf => ?_⟩
  have := h _ (R.stable g⁻¹ f hf)
  rwa [actP_apply, inv_inv] at this⟩

theorem mem_ker (a : R.P) : (a : D) ∈ R.ker ↔ ∀ f ∈ R.F, f a = 0 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.2, h⟩⟩

/-- The quotient. -/
abbrev Q : Type := D ⧸ R.ker

/-- The projection. -/
abbrev pr : D →* R.Q := QuotientGroup.mk' R.ker

/-- The image of `P`. -/
def B : Subgroup R.Q := R.P.map R.pr

instance : R.B.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

theorem pr_mem_B {x : D} (hx : x ∈ R.P) : R.pr x ∈ R.B := ⟨x, hx, rfl⟩

/-- The projection `P → B`. -/
def prB : R.P →* R.B := (R.pr.comp R.P.subtype).codRestrict R.B fun a => R.pr_mem_B a.2

theorem prB_surj : Function.Surjective R.prB := by
  rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

theorem pr_eq_iff (a b : R.P) : R.pr a = R.pr b ↔ ∀ f ∈ R.F, f a = f b := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    ← Subgroup.coe_inv, ← Subgroup.coe_mul, mem_ker]
  refine forall₂_congr fun f hf => ?_
  rw [R.char f hf, (R.char f hf).inv, neg_add_eq_zero]

/-- Evaluation as a homomorphism to the dual. -/
def ev : R.P →* Multiplicative (Module.Dual (ZMod l) R.F) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd ((LinearMap.proj a).comp R.F.subtype))
    fun a b => Multiplicative.toAdd.injective (LinearMap.ext fun f => R.char f f.2 a b)

theorem ker_ev : R.ev.ker = R.prB.ker := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Subtype.coe_inj]
  change _ ↔ R.pr a = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_ker]
  exact ⟨fun h f hf => congrArg (fun φ : Multiplicative (Module.Dual (ZMod l) R.F) =>
    φ.toAdd ⟨f, hf⟩) h, fun h => Multiplicative.toAdd.injective (LinearMap.ext fun f => h f f.2)⟩

/-- `B` embeds in the dual of `F`. -/
def emb : R.B →* Multiplicative (Module.Dual (ZMod l) R.F) :=
  (R.prB.liftOfSurjective R.prB_surj) ⟨R.ev, R.ker_ev.ge⟩

theorem emb_prB (a : R.P) : R.emb (R.prB a) = R.ev a :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem emb_inj : Function.Injective R.emb := by
  rw [injective_iff_map_eq_one]
  intro b hb
  obtain ⟨a, rfl⟩ := R.prB_surj b
  rw [emb_prB] at hb
  exact (R.ker_ev ▸ hb : a ∈ R.prB.ker)

instance [FiniteDimensional (ZMod l) R.F] : Finite R.B :=
  haveI : Finite (Module.Dual (ZMod l) R.F) := Module.finite_of_finite (ZMod l)
  Finite.of_injective _ R.emb_inj

theorem card_B_le [FiniteDimensional (ZMod l) R.F] : Nat.card R.B ≤ l ^ finrank (ZMod l) R.F := by
  haveI : Finite (Module.Dual (ZMod l) R.F) := Module.finite_of_finite (ZMod l)
  refine (Nat.card_le_card_of_injective _ R.emb_inj).trans_eq ?_
  rw [Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod l),
    Nat.card_zmod, Subspace.dual_finrank_eq]

theorem finite_Q [FiniteDimensional (ZMod l) R.F] [R.P.FiniteIndex] : Finite R.Q := by
  have : (R.ker.subgroupOf R.P).FiniteIndex := by
    have : R.ker.subgroupOf R.P = R.prB.ker := by
      ext a; rw [MonoidHom.mem_ker, ← Subtype.coe_inj]
      exact (QuotientGroup.eq_one_iff (N := R.ker) _).symm
    rw [this]; infer_instance
  have : R.ker.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (show R.ker ≤ R.P from fun _ h => h.1)]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  infer_instance

/-! ## Lemma 24 -/

theorem exists_lift {x : D} {z : R.Q}
    (h : QuotientGroup.mk' R.B z = QuotientGroup.mk' R.B (R.pr x)) :
    ∃ a : R.P, R.pr (x * a) = z := by
  obtain ⟨a, ha, e⟩ : (R.pr x)⁻¹ * z ∈ R.B := QuotientGroup.eq.1 h.symm
  exact ⟨⟨a, ha⟩, by rw [map_mul, e, mul_inv_cancel_left]⟩

theorem pr_mul_mul (x y : D) (a c : R.P) :
    R.pr (x * a) * R.pr (y * c) = R.pr (x * y) * R.pr (cjP R.P y⁻¹ a * c : R.P) := by
  simp only [← map_mul]
  congr 1
  simp only [Subgroup.coe_mul, coe_cjP]; group

/-- Comparing two commuting pairs of lifts. -/
theorem rel {x y : D} {a c a' c' : R.P} (h : Commute (R.pr (x * a)) (R.pr (y * c)))
    (h' : Commute (R.pr (x * a')) (R.pr (y * c')))
    {f : R.P → ZMod l} (hf : f ∈ R.F) (hfx : actP l R.P x f = f) :
    (actP l R.P y f - f) a = (actP l R.P y f - f) a' := by
  have e1 := h.eq
  have e2 := h'.eq
  rw [pr_mul_mul, pr_mul_mul] at e1 e2
  have e3 : R.pr ((cjP R.P y⁻¹ a * c * (cjP R.P x⁻¹ c * a)⁻¹ : R.P)) =
      R.pr ((cjP R.P y⁻¹ a' * c' * (cjP R.P x⁻¹ c' * a')⁻¹ : R.P)) := by
    have key : ∀ b d : R.P, R.pr (x * y) * R.pr b = R.pr (y * x) * R.pr d →
        R.pr ((b * d⁻¹ : R.P)) = (R.pr (x * y))⁻¹ * R.pr (y * x) := fun b d e => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
        mul_inv_eq_iff_eq_mul, mul_assoc, ← e, inv_mul_cancel_left]
    rw [key _ _ e1, key _ _ e2]

  have h3 := (R.pr_eq_iff _ _).1 e3 f hf
  have hc := R.char f hf
  have hx : ∀ b, f (cjP R.P x⁻¹ b) = f b := fun b => congrFun hfx b
  simp only [hc _, hc.inv, hx] at h3
  simp only [Pi.sub_apply, actP_apply]
  linear_combination h3

/-- The operator `(c - 1)(y - 1)`. -/
def op2 {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (s c : End F V) : End F V :=
  (c - 1) * (s - 1)

theorem op2_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (s c : End F V) (x : V) :
    op2 s c x = c (s x - x) - (s x - x) := rfl

/-- The displacement of `[x a, c]`. -/
def dsp (x c : D) (a : R.P) : R.P := cjP R.P (c * x * c⁻¹) a * (cjP R.P (c * x) a)⁻¹

theorem cm_mul (x c : D) (a : R.P) : cm (R.pr (x * a)) (R.pr c) = R.pr (cm x c * R.dsp x c a) := by
  simp only [← map_mul, ← map_inv, cm, dsp, Subgroup.coe_mul, Subgroup.coe_inv, coe_cjP]
  congr 1; group

theorem apply_dsp {x c : D} (hc : c⁻¹ = c) {f : R.P → ZMod l} (hf : f ∈ R.F)
    (hfx : actP l R.P (cm x c) f = f) (y : D)
    (hy : actP l R.P y (actP l R.P (cm x c) f) = actP l R.P (cm x c) (actP l R.P y f))
    (a : R.P) :
    (actP l R.P y f - f) (R.dsp x c a) = -op2 (actP l R.P y) (actP l R.P c) f (cjP R.P x a) := by
  have hd := R.char _ (sub_mem (R.stable y f hf) hf)
  have e : c * x * c⁻¹ = (cm x c)⁻¹ * x := by simp only [cm]; group
  rw [hfx] at hy
  have hx' : (actP l R.P y f - f) (cjP R.P (c * x * c⁻¹) a) = (actP l R.P y f - f) (cjP R.P x a) := by
    rw [e, ← cjP_cjP]
    exact congrArg₂ (· - ·) (congrFun hy.symm _) (congrFun hfx _)
  rw [dsp, hd, hd.inv, op2_apply, hx']
  simp only [Pi.sub_apply, actP_apply, hc, cjP_cjP]
  ring

/-- **Lemma 24**, dual form. -/
theorem card_commSet_mul_pow_le [FiniteDimensional (ZMod l) R.F] {x y c : D} (hc : c⁻¹ = c)
    {k : ℕ} (f : Fin k → R.P → ZMod l) (hf : ∀ i, f i ∈ R.F)
    (hfx : ∀ i, actP l R.P (cm x c) (f i) = f i)
    (hy : ∀ i, actP l R.P y (actP l R.P (cm x c) (f i)) = actP l R.P (cm x c) (actP l R.P y (f i)))
    (hs : Function.Surjective fun (a : R.P) i => op2 (actP l R.P y) (actP l R.P c) (f i) a) :
    Nat.card (commSet (QuotientGroup.mk' R.B) (R.pr c) (QuotientGroup.mk' R.B (R.pr x))
      (QuotientGroup.mk' R.B (R.pr y))) * l ^ k ≤ Nat.card R.B := by
  set S := commSet (QuotientGroup.mk' R.B) (R.pr c) (QuotientGroup.mk' R.B (R.pr x))
      (QuotientGroup.mk' R.B (R.pr y))
  have hcard : l ^ k = Nat.card (Fin k → ZMod l) := by simp
  rw [hcard, ← Nat.card_prod]
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · simp
  have hrep : ∀ s : S, ∃ a d : R.P, R.pr (x * a) = s ∧
      Commute (R.pr (cm x c * R.dsp x c a)) (R.pr (y * d)) := by
    rintro ⟨s, hs1, z, hz, hsz⟩
    obtain ⟨a, rfl⟩ := R.exists_lift hs1
    obtain ⟨d, rfl⟩ := R.exists_lift hz
    exact ⟨a, d, rfl, R.cm_mul x c a ▸ hsz⟩
  choose a d ha hac using hrep
  choose w hw using hs
  let T := op2 (actP l R.P y) (actP l R.P c)
  have hd : ∀ i, T (f i) ∈ R.F := fun i => by
    have := sub_mem (R.stable y _ (hf i)) (hf i)
    exact sub_mem (R.stable c _ this) this
  have hrel : ∀ s i, T (f i) (cjP R.P x (a s)) = T (f i) (cjP R.P x (a s₀)) := fun s i => by
    have := R.rel (hac s) (hac s₀) (hf i) (hfx i)
    rwa [R.apply_dsp hc (hf i) (hfx i) y (hy i), R.apply_dsp hc (hf i) (hfx i) y (hy i),
      neg_inj] at this
  let g : S × (Fin k → ZMod l) → R.P := fun p =>
    cjP R.P x (a p.1) * (cjP R.P x (a s₀))⁻¹ * w p.2
  have hg : ∀ p i, T (f i) (g p) = p.2 i := fun p i => by
    have hch := R.char _ (hd i)
    simp only [g]
    rw [hch, hch, hch.inv, hrel p.1 i, add_neg_cancel, zero_add]
    exact congrFun (hw p.2) i
  refine Nat.card_le_card_of_injective (fun p => R.prB (g p)) ?_
  rintro ⟨s, v⟩ ⟨s', v'⟩ (e : R.prB (g (s, v)) = R.prB (g (s', v')))
  have e' : R.pr (g (s, v)) = R.pr (g (s', v')) := congrArg Subtype.val e
  obtain rfl : v = v' := funext fun i => by
    have := (R.pr_eq_iff _ _).1 e' _ (hd i)
    rwa [hg, hg] at this
  simp only [g, Subgroup.coe_mul, Subgroup.coe_inv, coe_cjP, map_mul, map_inv, mul_left_inj,
    mul_right_inj] at e'
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [← ha s, ← ha s', map_mul, map_mul, e']

end CQ

end

end LayerExclusion.AB
end
