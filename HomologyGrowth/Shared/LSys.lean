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

public import HomologyGrowth.Shared.Lat
public import HomologyGrowth.ReductionTheory.Good

@[expose] public section

/-!
# Clamping of nearly self-dual lattices
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField
open ReductionTheory (IsI isI_int isI_zero isI_sum)

namespace Shared

noncomputable section

variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]

/-- `{x | c x ∈ A}`. -/
def pre (c : F) (A : Submodule (𝓞 F) V) : Submodule (𝓞 F) V :=
  A.comap ((DistribSMul.toLinearMap F V c).restrictScalars (𝓞 F))

@[simp] theorem mem_pre {c : F} {A : Submodule (𝓞 F) V} {x : V} : x ∈ pre c A ↔ c • x ∈ A :=
  Iff.rfl

/-- There are finitely many submodules between `A` and `B` when `M B ⊆ A`. -/
theorem finite_between {A B : Submodule (𝓞 F) V} (hB : B.FG) {M : ℕ} (hM : M ≠ 0)
    (h : ∀ x ∈ B, M • x ∈ A) : {C : Submodule (𝓞 F) V | A ≤ C ∧ C ≤ B}.Finite := by
  let B' : Submodule ℤ V := B.restrictScalars ℤ
  have : Module.Finite ℤ B' := .of_fg (hB.restrictScalars (R := ℤ))
  let A' : Submodule ℤ B' := (A.restrictScalars ℤ).comap B'.subtype
  have : Finite (B' ⧸ A') := Module.finite_of_fg_torsion _ fun q => by
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    refine ⟨⟨M, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hM)⟩, ?_⟩
    change (M : ℤ) • Submodule.Quotient.mk x = (0 : B' ⧸ A')
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, natCast_zsmul]
    exact h x x.2
  let f : Submodule (𝓞 F) V → Set (B' ⧸ A') := fun C => {q | ∃ x : B', (x : V) ∈ C ∧ A'.mkQ x = q}
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  have key : ∀ C C' : Submodule (𝓞 F) V, A ≤ C → C ≤ B → A ≤ C' → f C = f C' → C ≤ C' := by
    intro C C' _ hC hC' e x hx
    have : A'.mkQ ⟨x, hC hx⟩ ∈ f C' := e ▸ ⟨⟨x, hC hx⟩, hx, rfl⟩
    obtain ⟨y, hy, ey⟩ := this
    have : (y : V) - x ∈ A := (Submodule.Quotient.eq A').1 ey
    simpa using C'.sub_mem hy (hC' this)
  exact fun C hC C' hC' e => le_antisymm (key C C' hC.1 hC.2 hC'.1 e)
    (key C' C hC'.1 hC'.2 hC.1 e.symm)

theorem exists_nat_dvd {a : 𝓞 F} (ha : a ≠ 0) : ∃ M : ℕ, M ≠ 0 ∧ a ∣ (M : 𝓞 F) :=
  ⟨Ideal.absNorm (Ideal.span {a}), by simpa using ha,
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩

/-- A base lattice, a symmetric form integral on it, a shift and auxiliary operators. -/
structure LSys (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V]
    [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] where
  o : Submodule (𝓞 F) V
  fg : o.FG
  b : V → V → ℚ
  b_add : ∀ x x' y, b (x + x') y = b x y + b x' y
  b_comm : ∀ x y, b x y = b y x
  b_smul : ∀ (c : F) x y, b (c • x) y = b x (c • y)
  π : 𝓞 F
  π0 : π ≠ 0
  N : ℕ
  int : ∀ x ∈ o, ∀ y ∈ o, IsI (b x y)
  idx : ∀ x, (∀ y ∈ o, IsI (b x y)) → N • x ∈ o
  /-- Auxiliary operators preserving the lattices of the family. -/
  op : Set (V →+ V)
  op_smul : ∀ f ∈ op, ∀ (c : F) x, f (c • x) = c • f x
  op_o : ∀ f ∈ op, ∀ x ∈ o, f x ∈ o

namespace LSys

variable (D : LSys F V)

theorem b_add' (x y y' : V) : D.b x (y + y') = D.b x y + D.b x y' := by
  rw [D.b_comm, D.b_add, D.b_comm y, D.b_comm y']

theorem b_zero (y : V) : D.b 0 y = 0 := by
  have := D.b_add 0 0 y; rw [add_zero] at this; linarith

/-- The dual lattice. -/
def d (A : Submodule (𝓞 F) V) : Submodule (𝓞 F) V where
  carrier := {x | ∀ y ∈ A, IsI (D.b x y)}
  add_mem' ha hb y hy := by rw [b_add]; exact (ha y hy).add (hb y hy)
  zero_mem' y _ := by rw [b_zero]; exact isI_zero
  smul_mem' a x hx y hy := by
    rw [← algebraMap_smul F a x, b_smul]; exact hx _ (smul_int_mem A a hy)

theorem mem_d {A : Submodule (𝓞 F) V} {x : V} : x ∈ D.d A ↔ ∀ y ∈ A, IsI (D.b x y) := Iff.rfl

variable {D}

theorem d_anti {A B : Submodule (𝓞 F) V} (h : A ≤ B) : D.d B ≤ D.d A := fun _ hx y hy => hx y (h hy)

variable (D)

theorem d_sup (A B : Submodule (𝓞 F) V) : D.d (A ⊔ B) = D.d A ⊓ D.d B := by
  refine le_antisymm (le_inf (d_anti le_sup_left) (d_anti le_sup_right)) ?_
  rintro x ⟨h1, h2⟩ y hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
  rw [b_add']; exact (h1 u hu).add (h2 v hv)

theorem le_dd (A : Submodule (𝓞 F) V) : A ≤ D.d (D.d A) := fun x hx y hy => by
  rw [b_comm]; exact hy x hx

/-- `π ^ k`. -/
def p (k : ℕ) : F := oi D.π ^ k

theorem p_ne (k : ℕ) : D.p k ≠ 0 := pow_ne_zero _ (by simpa using D.π0)

@[simp] theorem p_zero : D.p 0 = 1 := pow_zero _

theorem p_add (k l : ℕ) : D.p (k + l) = D.p k * D.p l := pow_add _ _ _

theorem p_mem (k : ℕ) {A : Submodule (𝓞 F) V} {x : V} (hx : x ∈ A) : D.p k • x ∈ A := by
  have := smul_int_mem A (D.π ^ k) hx
  rwa [oi, map_pow] at this

theorem p_surj (k : ℕ) (x : V) : ∃ y, D.p k • y = x := ⟨(D.p k)⁻¹ • x, smul_inv_smul₀ (D.p_ne k) x⟩

/-- `π^k A ⊆ B`. -/
def Le (k : ℕ) (A B : Submodule (𝓞 F) V) : Prop := ∀ x ∈ A, D.p k • x ∈ B

variable {D}

theorem Le.of_le {A B : Submodule (𝓞 F) V} (h : A ≤ B) : D.Le 0 A B := fun x hx => by
  simpa using h hx

theorem Le.mono {k l : ℕ} {A B : Submodule (𝓞 F) V} (h : D.Le k A B) (hkl : k ≤ l) :
    D.Le l A B := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hkl
  intro x hx; rw [p_add, mul_smul]; exact D.p_mem e (h x hx)

theorem Le.trans {k l : ℕ} {A B C : Submodule (𝓞 F) V} (h : D.Le k A B) (h' : D.Le l B C) :
    D.Le (k + l) A C := fun x hx => by rw [add_comm, p_add, mul_smul]; exact h' _ (h x hx)

theorem Le.sup {k : ℕ} {A B A' B' : Submodule (𝓞 F) V} (h : D.Le k A A') (h' : D.Le k B B') :
    D.Le k (A ⊔ B) (A' ⊔ B') := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [smul_add]; exact Submodule.add_mem_sup (h u hu) (h' v hv)

variable (D)

/-- `π^k o`. -/
def up (k : ℕ) : Submodule (𝓞 F) V := pre (D.p k)⁻¹ D.o
/-- `π^(-k) o`. -/
def dn (k : ℕ) : Submodule (𝓞 F) V := pre (D.p k) D.o

theorem mem_dn {k : ℕ} {x : V} : x ∈ D.dn k ↔ D.p k • x ∈ D.o := Iff.rfl

@[simp] theorem p_mem_up {k : ℕ} {x : V} : D.p k • x ∈ D.up k ↔ x ∈ D.o := by
  rw [up, mem_pre, inv_smul_smul₀ (D.p_ne k)]

theorem mem_up {k : ℕ} {x : V} : x ∈ D.up k ↔ ∃ y ∈ D.o, D.p k • y = x := by
  obtain ⟨y, rfl⟩ := D.p_surj k x
  rw [p_mem_up]
  exact ⟨fun h => ⟨y, h, rfl⟩, by rintro ⟨z, hz, e⟩; rwa [smul_right_injective V (D.p_ne k) e] at hz⟩

theorem up_le {k : ℕ} {A : Submodule (𝓞 F) V} : D.up k ≤ A ↔ D.Le k D.o A :=
  ⟨fun h x hx => h (D.p_mem_up.2 hx), fun h x hx => by
    obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx; exact h y hy⟩

theorem le_dn {k : ℕ} {A : Submodule (𝓞 F) V} : A ≤ D.dn k ↔ D.Le k A D.o := Iff.rfl

theorem up_zero : D.up 0 = D.o := by ext x; simp [up]
theorem dn_zero : D.dn 0 = D.o := by ext x; simp [dn]

theorem up_anti {k l : ℕ} (h : k ≤ l) : D.up l ≤ D.up k := D.up_le.2 ((D.up_le.1 le_rfl).mono h)
theorem dn_mono {k l : ℕ} (h : k ≤ l) : D.dn k ≤ D.dn l := D.le_dn.2 ((D.le_dn.1 le_rfl).mono h)

theorem up_le_dn (k l : ℕ) : D.up k ≤ D.dn l :=
  (D.up_anti (Nat.zero_le k)).trans (by rw [up_zero, ← dn_zero D]; exact D.dn_mono (Nat.zero_le l))

/-- Commensurable with `o` through powers of `π`. -/
def Cm (A : Submodule (𝓞 F) V) : Prop := ∃ k, D.Le k D.o A ∧ D.Le k A D.o

theorem cm_of {k : ℕ} {A : Submodule (𝓞 F) V} (h1 : D.up k ≤ A) (h2 : A ≤ D.dn k) : D.Cm A :=
  ⟨k, D.up_le.1 h1, h2⟩

theorem cm_o : D.Cm D.o := ⟨0, Le.of_le le_rfl, Le.of_le le_rfl⟩
theorem cm_up (k : ℕ) : D.Cm (D.up k) := D.cm_of le_rfl (D.up_le_dn k k)
theorem cm_dn (k : ℕ) : D.Cm (D.dn k) := D.cm_of (D.up_le_dn k k) le_rfl

variable {D}

theorem Cm.bounds {A : Submodule (𝓞 F) V} (h : D.Cm A) : ∃ k, D.up k ≤ A ∧ A ≤ D.dn k :=
  let ⟨k, h1, h2⟩ := h; ⟨k, D.up_le.2 h1, h2⟩

theorem Cm.sup {A B : Submodule (𝓞 F) V} (h : D.Cm A) (h' : D.Cm B) : D.Cm (A ⊔ B) := by
  obtain ⟨k, h1, h2⟩ := h.bounds
  obtain ⟨l, -, h3⟩ := h'.bounds
  exact D.cm_of (k := k + l) ((D.up_anti (Nat.le_add_right _ _)).trans (h1.trans le_sup_left))
    (sup_le (h2.trans (D.dn_mono (Nat.le_add_right _ _))) (h3.trans (D.dn_mono (Nat.le_add_left _ _))))

theorem Cm.inf {A B : Submodule (𝓞 F) V} (h : D.Cm A) (h' : D.Cm B) : D.Cm (A ⊓ B) := by
  obtain ⟨k, h1, h2⟩ := h.bounds
  obtain ⟨l, h3, -⟩ := h'.bounds
  exact D.cm_of (k := k + l)
    (le_inf ((D.up_anti (Nat.le_add_right _ _)).trans h1) ((D.up_anti (Nat.le_add_left _ _)).trans h3))
    (inf_le_left.trans (h2.trans (D.dn_mono (Nat.le_add_right _ _))))

/-- Every lattice of the family is sandwiched by integer multiples. -/
theorem Cm.nat {A : Submodule (𝓞 F) V} (h : D.Cm A) :
    ∃ M : ℕ, M ≠ 0 ∧ (∀ x ∈ D.o, M • x ∈ A) ∧ ∀ x ∈ A, M • x ∈ D.o := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨M, hM, c, hc⟩ := exists_nat_dvd (pow_ne_zero k D.π0)
  have e : ∀ x : V, M • x = oi c • D.p k • x := fun x => by
    rw [nsmul_eq_f (F := F), smul_smul, p, ← map_pow, ← map_mul, mul_comm, ← hc, map_natCast]
  exact ⟨M, hM, fun x hx => e x ▸ smul_int_mem _ c (h1 x hx),
    fun x hx => e x ▸ smul_int_mem _ c (h2 x hx)⟩

theorem Cm.fg {A : Submodule (𝓞 F) V} (h : D.Cm A) : A.FG := by
  obtain ⟨k, -, h2⟩ := h
  let f : V →ₗ[𝓞 F] V := (DistribSMul.toLinearMap F V (D.p k)).restrictScalars (𝓞 F)
  refine Submodule.fg_of_fg_map_injective f (smul_right_injective V (D.p_ne k)) ?_
  have := isNoetherian_of_fg_of_noetherian _ D.fg
  exact Submodule.FG.of_le (T := D.o) D.fg (Submodule.map_le_iff_le_comap.2 h2)

/-! ### The family -/

variable (D)

structure Good (A : Submodule (𝓞 F) V) : Prop where
  cm : D.Cm A
  int : A ≤ D.d A
  idx : ∀ x ∈ D.d A, D.N • x ∈ A
  op : ∀ f ∈ D.op, ∀ x ∈ A, f x ∈ A

theorem good0 : D.Good D.o := ⟨D.cm_o, fun x hx y hy => D.int x hx y hy, D.idx, D.op_o⟩

theorem b_up_dn {k : ℕ} {x y : V} (hx : x ∈ D.up k) (hy : y ∈ D.dn k) : IsI (D.b x y) := by
  obtain ⟨z, hz, rfl⟩ := D.mem_up.1 hx
  rw [b_smul]; exact D.int z hz _ hy

theorem idx_up {t : ℕ} {x : V} (hx : x ∈ D.d (D.up t)) : D.N • x ∈ D.dn t := by
  rw [mem_dn, smul_comm]
  exact D.idx _ fun y hy => by rw [b_smul]; exact hx _ (D.p_mem_up.2 hy)

theorem idx_dn {t : ℕ} {x : V} (hx : x ∈ D.d (D.dn t)) : D.N • x ∈ D.up t := by
  obtain ⟨x, rfl⟩ := D.p_surj t x
  rw [smul_comm, p_mem_up]
  refine D.idx _ fun y hy => ?_
  obtain ⟨y, rfl⟩ := D.p_surj t y
  rw [← b_smul]; exact hx _ hy

/-- The clamped lattice. -/
def cl (t : ℕ) (A : Submodule (𝓞 F) V) : Submodule (𝓞 F) V := (A ⊔ D.up t) ⊓ D.dn t

theorem up_le_cl (t : ℕ) (A : Submodule (𝓞 F) V) : D.up t ≤ D.cl t A :=
  le_inf le_sup_right (D.up_le_dn t t)

theorem cl_zero (A : Submodule (𝓞 F) V) : D.cl 0 A = D.o :=
  le_antisymm ((inf_le_right : D.cl 0 A ≤ D.dn 0).trans D.dn_zero.le)
    (D.up_zero.ge.trans (D.up_le_cl 0 A))

variable {D}

theorem Good.cl_stop {A : Submodule (𝓞 F) V} (h : D.Good A) : ∃ t, ∀ t' ≥ t, D.cl t' A = A := by
  obtain ⟨k, h1, h2⟩ := h.cm.bounds
  exact ⟨k, fun t ht => by
    rw [cl, sup_eq_left.2 ((D.up_anti ht).trans h1), inf_eq_left.2 (h2.trans (D.dn_mono ht))]⟩

theorem op_sup {f : V →+ V} {A B : Submodule (𝓞 F) V} (hA : ∀ x ∈ A, f x ∈ A)
    (hB : ∀ x ∈ B, f x ∈ B) : ∀ x ∈ A ⊔ B, f x ∈ A ⊔ B := fun x hx => by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]; exact Submodule.add_mem_sup (hA u hu) (hB v hv)

theorem op_pre {f : V →+ V} (hf : f ∈ D.op) (c : F) : ∀ x ∈ pre c D.o, f x ∈ pre c D.o :=
  fun x hx => by rw [mem_pre, ← D.op_smul f hf]; exact D.op_o f hf _ hx

theorem Good.cl (hD : ∀ A B, D.Cm A → D.Cm B → D.d (A ⊓ B) = D.d A ⊔ D.d B)
    {A : Submodule (𝓞 F) V} (h : D.Good A) (t : ℕ) : D.Good (D.cl t A) := by
  refine ⟨D.cm_of (D.up_le_cl t A) inf_le_right, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.1 hy
    have e1 := D.b_up_dn hv hy'
    have e2 := D.b_up_dn hv' hx'
    have e3 := D.b_up_dn hv (D.up_le_dn t t hv')
    rw [b_comm] at e2
    have e4 := h.int hu u' hu'
    rw [b_add'] at e1
    rw [b_add] at e2
    rw [b_add, b_add', b_add']
    convert ((e4.add e1).add e2).sub e3 using 1; ring
  · intro x hx
    rw [LSys.cl, hD _ _ (h.cm.sup (D.cm_up t)) (D.cm_dn t)] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    rw [d_sup] at hu
    rw [smul_add]
    exact add_mem ⟨Submodule.mem_sup_left (h.idx u hu.1), D.idx_up hu.2⟩
      (D.up_le_cl t A (D.idx_dn hv))
  · rintro f hf x ⟨hx, hx'⟩
    exact ⟨op_sup (h.op f hf) (op_pre hf _) x hx, op_pre hf _ x hx'⟩

theorem le_up_succ (t : ℕ) : D.Le 1 (D.up t) (D.up (t + 1)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := D.mem_up.1 hx
  rw [smul_smul, ← p_add, add_comm]; exact D.p_mem_up.2 hy

theorem le_dn_succ (t : ℕ) : D.Le 1 (D.dn (t + 1)) (D.dn t) := fun x hx => by
  rw [mem_dn, smul_smul, ← p_add]; exact hx

theorem le_self (k : ℕ) (A : Submodule (𝓞 F) V) : D.Le k A A := fun _ hx => D.p_mem k hx

theorem cl_step (A : Submodule (𝓞 F) V) (t : ℕ) :
    D.Le 1 (D.cl t A) (D.cl (t + 1) A) ∧ D.Le 1 (D.cl (t + 1) A) (D.cl t A) :=
  ⟨fun x hx => ⟨(le_self 1 A).sup (le_up_succ t) x hx.1, D.dn_mono (Nat.le_succ t) (D.p_mem 1 hx.2)⟩,
    fun x hx => ⟨(le_self 1 A).sup (fun y hy => D.up_anti (Nat.le_succ t) (D.p_mem 1 hy)) x hx.1,
      le_dn_succ t x hx.2⟩⟩

theorem cl_lip {r : ℕ} {A B : Submodule (𝓞 F) V} (h : D.Le r A B) (t : ℕ) :
    D.Le r (D.cl t A) (D.cl t B) := fun x hx =>
  ⟨h.sup (le_self r _) x hx.1, D.p_mem r hx.2⟩

theorem finite_near (r : ℕ) {A : Submodule (𝓞 F) V} (hA : D.Cm A) :
    {B | D.Le r A B ∧ D.Le r B A}.Finite := by
  obtain ⟨M, hM, c, hc⟩ := exists_nat_dvd (pow_ne_zero (r + r) D.π0)
  have hB : (pre (D.p r) A).FG := by
    let f : V →ₗ[𝓞 F] V := (DistribSMul.toLinearMap F V (D.p r)).restrictScalars (𝓞 F)
    exact Submodule.fg_of_fg_map_injective f (smul_right_injective V (D.p_ne r))
      (hA.fg.of_le (Submodule.map_comap_le _ _))
  refine (finite_between (A := pre (D.p r)⁻¹ A) hB hM fun x hx => ?_).subset fun B hB => ⟨?_, hB.2⟩
  · rw [mem_pre, nsmul_eq_f (F := F), smul_smul]
    have : (D.p r)⁻¹ * M = oi c * D.p r := by
      have e : (M : F) = D.p (r + r) * oi c := by
        rw [p, ← map_pow, ← map_mul, ← hc, map_natCast]
      have := D.p_ne r
      rw [e, p_add]; field_simp
    rw [this, mul_smul]; exact smul_int_mem _ c hx
  · intro x hx
    have : D.p r • (D.p r)⁻¹ • x ∈ B := hB.1 _ hx
    rwa [smul_inv_smul₀ (D.p_ne r)] at this

end LSys

end

end Shared
