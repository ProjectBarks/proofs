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
public import CubicKernel.Approx.Weak
public import CubicKernel.Binorm.Main

@[expose] public section

/-! # Continuity at a place -/

open TensorProduct CubicKernel.Defs Module WithZero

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

variable {Z : Setup} {v : Place}

/-- Eventually near, for a decreasing family of neighbourhoods. -/
def Ev {A : Type} (a : ℕ → A → Prop) (P : A → Prop) : Prop := ∃ m : ℕ, ∀ x, a m x → P x

/-- Continuity between families of neighbourhoods. -/
def Ct {A B : Type} (a : ℕ → A → Prop) (b : ℕ → B → Prop) (f : A → B) : Prop :=
  ∀ n : ℕ, Ev a fun x ↦ b n (f x)

/-- A decreasing family. -/
def Anti {A : Type} (a : ℕ → A → Prop) : Prop := ∀ ⦃m n : ℕ⦄ ⦃x : A⦄, m ≤ n → a n x → a m x

section
variable {A B C E : Type} {a : ℕ → A → Prop} {b : ℕ → B → Prop} {c : ℕ → C → Prop}
  {e : ℕ → E → Prop}

theorem Ev.mono {P Q : A → Prop} (h : Ev a P) (hPQ : ∀ x, P x → Q x) : Ev a Q :=
  let ⟨m, hm⟩ := h; ⟨m, fun x hx ↦ hPQ x (hm x hx)⟩

theorem Ev.and (ha : Anti a) {P Q : A → Prop} (hP : Ev a P) (hQ : Ev a Q) :
    Ev a fun x ↦ P x ∧ Q x :=
  let ⟨m, hm⟩ := hP
  let ⟨l, hl⟩ := hQ
  ⟨m + l, fun x hx ↦ ⟨hm x (ha (Nat.le_add_right _ _) hx), hl x (ha (Nat.le_add_left _ _) hx)⟩⟩

theorem Ev.all {ι : Type} (ha : Anti a) (s : Finset ι) {P : ι → A → Prop}
    (h : ∀ i ∈ s, Ev a (P i)) : Ev a fun x ↦ ∀ i ∈ s, P i x :=
  (BN.exists_bound s (fun i m ↦ ∀ x, a m x → P i x)
    (fun _ _ _ hle h x hx ↦ h x (ha hle hx)) h).imp fun _ hk x hx i hi ↦ hk i hi x hx

theorem Ev.pre {P : B → Prop} {f : A → B} (hf : Ct a b f) (h : Ev b P) : Ev a fun x ↦ P (f x) :=
  let ⟨m, hm⟩ := h; (hf m).mono fun _ ↦ hm _

theorem Ct.comp {f : A → B} {g : B → C} (hg : Ct b c g) (hf : Ct a b f) :
    Ct a c fun x ↦ g (f x) := fun n ↦
  let ⟨_, hm⟩ := hg n; (hf _).mono fun _ ↦ hm _

theorem Ct.congr {f g : A → B} (hf : Ct a b f) (h : ∀ x, f x = g x) : Ct a b g :=
  funext h ▸ hf

theorem Ct.pair (ha : Anti a) {f : A → B} {g : A → C} (op : B → C → E) (hf : Ct a b f)
    (hg : Ct a c g) (hop : ∀ n, ∃ m, ∀ y z, b m y → c m z → e n (op y z)) :
    Ct a e fun x ↦ op (f x) (g x) := fun n ↦
  let ⟨m, hm⟩ := hop n
  ((hf m).and ha (hg m)).mono fun _ h ↦ hm _ _ h.1 h.2

end

/-! ### Depth functions -/

/-- An ultrametric depth on an additive group. -/
structure Dep (A : Type) [AddCommGroup A] where
  d : ℤ → A → Prop
  zero : ∀ n, d n 0
  add : ∀ {n x y}, d n x → d n y → d n (x + y)
  neg : ∀ {n x}, d n x → d n (-x)
  mono : ∀ {m n x}, d n x → m ≤ n → d m x
  bd : ∀ x, ∃ k : ℕ, d (-k) x

namespace Dep
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (δ : Dep A) {ε : Dep B} {ζ : Dep C}

theorem sub {n : ℤ} {x y : A} (hx : δ.d n x) (hy : δ.d n y) : δ.d n (x - y) := by
  rw [sub_eq_add_neg]; exact δ.add hx (δ.neg hy)

/-- Neighbourhoods of `x₀`. -/
def nb (x₀ : A) : ℕ → A → Prop := fun n x ↦ δ.d n (x - x₀)

theorem anti (x₀ : A) : Anti (δ.nb x₀) := fun _ _ _ h hx ↦ δ.mono hx (Int.ofNat_le.2 h)

theorem self (x₀ : A) (n : ℕ) : δ.nb x₀ n x₀ := by simp [nb, δ.zero]

theorem shift (k : ℕ) (n : ℕ) : ((n + k : ℕ) : ℤ) + -(k : ℤ) = n := by push_cast; ring

end Dep

/-- `f` is continuous at `x₀` for the given depths. -/
def Cn {A B : Type} [AddCommGroup A] [AddCommGroup B] (δ : Dep A) (ε : Dep B) (x₀ : A)
    (f : A → B) : Prop := Ct (δ.nb x₀) (ε.nb (f x₀)) f

namespace Cn
variable {A B C E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
  {δ : Dep A} {ε : Dep B} {ζ : Dep C} {η : Dep E} {x₀ : A}

theorem id' : Cn δ δ x₀ fun x ↦ x := fun n ↦ ⟨n, fun _ h ↦ h⟩

theorem const (y : B) : Cn δ ε x₀ fun _ ↦ y := fun n ↦ ⟨0, fun _ _ ↦ ε.self y n⟩

theorem comp {f : A → B} {g : B → C} (hg : Cn ε ζ (f x₀) g) (hf : Cn δ ε x₀ f) :
    Cn δ ζ x₀ fun x ↦ g (f x) := Ct.comp hg hf

theorem congr {f g : A → B} (hf : Cn δ ε x₀ f) (h : ∀ x, f x = g x) : Cn δ ε x₀ g :=
  funext h ▸ hf

theorem add {f g : A → B} (hf : Cn δ ε x₀ f) (hg : Cn δ ε x₀ g) : Cn δ ε x₀ fun x ↦ f x + g x :=
  Ct.pair (δ.anti x₀) (· + ·) hf hg fun n ↦ ⟨n, fun y z hy hz ↦ by
    have := ε.add hy hz; rwa [show y - f x₀ + (z - g x₀) = y + z - (f x₀ + g x₀) by abel] at this⟩

theorem sub {f g : A → B} (hf : Cn δ ε x₀ f) (hg : Cn δ ε x₀ g) : Cn δ ε x₀ fun x ↦ f x - g x :=
  Ct.pair (δ.anti x₀) (· - ·) hf hg fun n ↦ ⟨n, fun y z hy hz ↦ by
    have := ε.sub hy hz; rwa [show y - f x₀ - (z - g x₀) = y - z - (f x₀ - g x₀) by abel] at this⟩

theorem neg {f : A → B} (hf : Cn δ ε x₀ f) : Cn δ ε x₀ fun x ↦ -f x := fun n ↦
  (hf n).mono fun x hx ↦ by
    have := ε.neg hx; rwa [show -(f x - f x₀) = -f x - -f x₀ by abel] at this

/-- A map with bounded loss is continuous. -/
theorem of_loss {f : A → B} (k : ℕ) (h : ∀ (n : ℤ) x, δ.d n (x - x₀) → ε.d (n - k) (f x - f x₀)) :
    Cn δ ε x₀ f := fun n ↦ ⟨n + k, fun x hx ↦ by
  have := h _ x hx; rwa [show ((n + k : ℕ) : ℤ) - k = n by push_cast; ring] at this⟩

/-- A bilinear bounded operation is continuous. -/
theorem bilin {f : A → B} {g : A → C} (op : B → C → E)
    (hsub : ∀ y y' z z', op y z - op y' z' = op (y - y') z + op y' (z - z'))
    (hop : ∀ {i j y z}, ε.d i y → ζ.d j z → η.d (i + j) (op y z))
    (hf : Cn δ ε x₀ f) (hg : Cn δ ζ x₀ g) : Cn δ η x₀ fun x ↦ op (f x) (g x) := by
  obtain ⟨k, hk⟩ := ε.bd (f x₀)
  obtain ⟨l, hl⟩ := ζ.bd (g x₀)
  refine Ct.pair (δ.anti x₀) op hf hg fun n ↦ ⟨n + k + l, fun y z hy hz ↦ ?_⟩
  change η.d n (op y z - op (f x₀) (g x₀))
  rw [hsub]
  have hz' : ζ.d (-l) z := by
    simpa using ζ.add (ζ.mono hz (by omega)) hl
  exact η.add (η.mono (hop hy hz') (by push_cast; omega)) (η.mono (hop hk hz) (by push_cast; omega))

end Cn

/-! ### The depths at `v` -/

variable (v) in
def depL : Dep (Kv v) :=
  ⟨VDeep v, vdeep_zero, VDeep.add, VDeep.neg, VDeep.mono, exists_vdeep⟩

variable (Z v) in
def depB : Dep (Z.Dv v) := ⟨Dp v, dp_zero, Dp.add, Dp.neg, Dp.mono, exists_dp⟩

variable (v) in
/-- Depth of a rational number at `v`. -/
def depQ : Dep ℚ where
  d n q := VDeep v n (q : Kv v)
  zero n := by simpa using vdeep_zero n
  add h h' := by push_cast; exact VDeep.add h h'
  neg h := by push_cast; exact VDeep.neg h
  mono h h' := VDeep.mono h h'
  bd q := exists_vdeep _

variable (Z v) in
/-- Depth of an element of `D` at `v`. -/
def depD : Dep Z.D where
  d n x := Dp v n (Z.loc v x)
  zero n := by simpa using dp_zero n
  add h h' := by rw [map_add]; exact h.add h'
  neg h := by rw [map_neg]; exact h.neg
  mono h h' := h.mono h'
  bd x := exists_dp _

section D
variable {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f g : A → Z.D} {r s : A → ℚ}

theorem Cn.mulD (hf : Cn δ (depD Z v) x₀ f) (hg : Cn δ (depD Z v) x₀ g) :
    Cn δ (depD Z v) x₀ fun x ↦ f x * g x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by noncomm_ring)
    (fun h h' ↦ by change Dp v _ (Z.loc v _); rw [map_mul]; exact Dp.mul h h') hf hg

theorem Cn.mulQ (hf : Cn δ (depQ v) x₀ r) (hg : Cn δ (depQ v) x₀ s) :
    Cn δ (depQ v) x₀ fun x ↦ r x * s x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by ring)
    (fun h h' ↦ by change VDeep v _ ((_ : ℚ) : Kv v); rw [Rat.cast_mul]; exact VDeep.mul h h')
    hf hg

theorem Cn.smulD (hf : Cn δ (depQ v) x₀ r) (hg : Cn δ (depD Z v) x₀ g) :
    Cn δ (depD Z v) x₀ fun x ↦ r x • g x :=
  Cn.bilin (· • ·) (fun _ _ _ _ ↦ by rw [sub_smul, smul_sub]; abel)
    (fun h h' ↦ by change Dp v _ (Z.loc v _); rw [loc_smul]; exact Dp.smul h h') hf hg

theorem Cn.trD (hf : Cn δ (depD Z v) x₀ f) : Cn δ (depQ v) x₀ fun x ↦ trd (f x) := fun n ↦
  (hf n).mono fun x hx ↦ by
    change VDeep v n ((trd (f x) - trd (f x₀) : ℚ) : Kv v)
    rw [← map_sub, ← trdB_loc]; exact Dp.trd hx

theorem Cn.powD (hf : Cn δ (depD Z v) x₀ f) (n : ℕ) : Cn δ (depD Z v) x₀ fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depD Z v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulD hf

theorem Cn.powQ (hf : Cn δ (depQ v) x₀ r) (n : ℕ) : Cn δ (depQ v) x₀ fun x ↦ r x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depQ v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulQ hf

theorem Cn.midD (hf : Cn δ (depD Z v) x₀ f) : Cn δ (depQ v) x₀ fun x ↦ mid (f x) :=
  (Cn.const _).mulQ ((hf.trD.powQ 2).sub (hf.powD 2).trD)

theorem Cn.nrdD (hf : Cn δ (depD Z v) x₀ f) : Cn δ (depQ v) x₀ fun x ↦ nrdQ (f x) :=
  (Cn.const _).mulQ ((((hf.trD.powQ 3).sub (((Cn.const _).mulQ hf.trD).mulQ (hf.powD 2).trD))).add
    ((Cn.const _).mulQ (hf.powD 3).trD))

theorem Cn.adjD (hf : Cn δ (depD Z v) x₀ f) : Cn δ (depD Z v) x₀ fun x ↦ adj (f x) :=
  ((hf.powD 2).sub (hf.trD.smulD hf)).add (hf.midD.smulD (Cn.const _))

end D

/-- A nonzero rational stays nonzero nearby. -/
theorem ev_ne_zero {q₀ : ℚ} (h : q₀ ≠ 0) : Ev ((depQ v).nb q₀) fun q ↦ q ≠ 0 := by
  have h' : (q₀ : Kv v) ≠ 0 := Rat.cast_ne_zero.2 h
  obtain ⟨k, hk⟩ := exists_valued_eq h'
  refine ⟨(k + 1).toNat, fun q hq h0 ↦ ?_⟩
  subst h0
  have hq' : VDeep v (k + 1) (((0 - q₀ : ℚ) : Kv v)) := VDeep.mono hq (by omega)
  rw [Rat.cast_sub, Rat.cast_zero] at hq'
  have := valued_eq_of_near hk hq'
  rw [map_zero] at this
  exact exp_ne_zero this.symm

theorem ev_ne_zeroD {x₀ : Z.D} (h : x₀ ≠ 0) : Ev ((depD Z v).nb x₀) fun x ↦ x ≠ 0 :=
  (Ev.pre (f := fun x : Z.D ↦ nrdQ x) (Cn.nrdD (v := v) (x₀ := x₀) Cn.id')
    (ev_ne_zero (nrdQ_eq_zero.not.2 h))).mono fun _ h ↦ nrdQ_eq_zero.not.1 h

section B
variable {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f g : A → Z.Dv v} {r s : A → Kv v}

theorem Cn.mulB (hf : Cn δ (depB Z v) x₀ f) (hg : Cn δ (depB Z v) x₀ g) :
    Cn δ (depB Z v) x₀ fun x ↦ f x * g x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by noncomm_ring) (fun h h' ↦ Dp.mul h h') hf hg

theorem Cn.mulL (hf : Cn δ (depL v) x₀ r) (hg : Cn δ (depL v) x₀ s) :
    Cn δ (depL v) x₀ fun x ↦ r x * s x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by ring) (fun h h' ↦ VDeep.mul h h') hf hg

theorem Cn.smulB (hf : Cn δ (depL v) x₀ r) (hg : Cn δ (depB Z v) x₀ g) :
    Cn δ (depB Z v) x₀ fun x ↦ r x • g x :=
  Cn.bilin (· • ·) (fun _ _ _ _ ↦ by rw [sub_smul, smul_sub]; abel)
    (fun h h' ↦ Dp.smul h h') hf hg

theorem Cn.trB (hf : Cn δ (depB Z v) x₀ f) : Cn δ (depL v) x₀ fun x ↦ trdB (f x) := fun n ↦
  (hf n).mono fun x hx ↦ by
    change VDeep v n (trdB (f x) - trdB (f x₀))
    rw [← map_sub]; exact Dp.trd hx

theorem Cn.powB (hf : Cn δ (depB Z v) x₀ f) (n : ℕ) : Cn δ (depB Z v) x₀ fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depB Z v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulB hf

theorem Cn.powL (hf : Cn δ (depL v) x₀ r) (n : ℕ) : Cn δ (depL v) x₀ fun x ↦ r x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depL v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulL hf

theorem Cn.midB (hf : Cn δ (depB Z v) x₀ f) : Cn δ (depL v) x₀ fun x ↦ midB (f x) :=
  (Cn.const _).mulL ((hf.trB.powL 2).sub (hf.powB 2).trB)

theorem Cn.nrdB (hf : Cn δ (depB Z v) x₀ f) : Cn δ (depL v) x₀ fun x ↦ nrdB (f x) :=
  (Cn.const _).mulL ((((hf.trB.powL 3).sub (((Cn.const _).mulL hf.trB).mulL (hf.powB 2).trB))).add
    ((Cn.const _).mulL (hf.powB 3).trB))

end B

theorem cn_loc (x₀ : Z.D) : Cn (depD Z v) (depB Z v) x₀ fun x ↦ Z.loc v x := fun n ↦
  ⟨n, fun x hx ↦ by change Dp v n (Z.loc v x - Z.loc v x₀); rw [← map_sub]; exact hx⟩

end

end CubicKernel.Core.AM
