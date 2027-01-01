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

public import OddDegreeKernel.Orders.Level
import all OddDegreeKernel.Orders.Level

/-! # Continuity at a place -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Mv

open TensorProduct OddDegreeKernel Module WithZero Inputs LayerPart.Ord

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
  ⟨VDeep v, vdeep_null, vd_add, vd_neg, vd_mono, exists_vdeep⟩

variable (Z v) in
def depB : Dep (Z.Dv v) := ⟨Dp v, dp_zero, Dp.add, Dp.neg, Dp.mono, exists_dp⟩

section B
variable {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f g : A → Z.Dv v} {r s : A → Kv v}

theorem Cn.mulB (hf : Cn δ (depB Z v) x₀ f) (hg : Cn δ (depB Z v) x₀ g) :
    Cn δ (depB Z v) x₀ fun x ↦ f x * g x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by noncomm_ring) (fun h h' ↦ Dp.mul h h') hf hg

theorem Cn.mulL (hf : Cn δ (depL v) x₀ r) (hg : Cn δ (depL v) x₀ s) :
    Cn δ (depL v) x₀ fun x ↦ r x * s x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by ring) (fun h h' ↦ vd_mul h h') hf hg

theorem Cn.smulB (hf : Cn δ (depL v) x₀ r) (hg : Cn δ (depB Z v) x₀ g) :
    Cn δ (depB Z v) x₀ fun x ↦ r x • g x :=
  Cn.bilin (· • ·) (fun _ _ _ _ ↦ by rw [sub_smul, smul_sub]; abel)
    (fun h h' ↦ Dp.smul h h') hf hg

theorem Cn.co (hf : Cn δ (depB Z v) x₀ f) (i : Ix Z) :
    Cn δ (depL v) x₀ fun x ↦ co (Kv v) (f x) i :=
  Cn.comp (f := f) (g := fun y ↦ LayerPart.Ord.co (Kv v) y i)
    (Cn.of_loss (ordN v (cond Z)) fun n x hx ↦ by
      have := Dp.cd hx i
      rwa [map_sub] at this) hf

theorem Cn.poly (hf : Cn δ (depB Z v) x₀ f) (p : MvPolynomial (Ix Z) ℚ) :
    Cn δ (depL v) x₀ fun x ↦
      MvPolynomial.eval₂ (algebraMap ℚ (Kv v)) (LayerPart.Ord.co (Kv v) (f x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval₂_C] using Cn.const (δ := δ) (x₀ := x₀) (ε := depL v) _
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mulL (hf.co i)

theorem Cn.powB (hf : Cn δ (depB Z v) x₀ f) (n : ℕ) : Cn δ (depB Z v) x₀ fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depB Z v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulB hf

theorem Cn.nrdB (hf : Cn δ (depB Z v) x₀ f) :
    Cn δ (depL v) x₀ fun x ↦ LayerPart.Ord.nrdB (f x) := hf.poly (npoly Z)

end B

/-- A common bound for finitely many thresholds. -/
theorem exists_common {ι : Type*} (V : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ v a b, a ≤ b → P v a → P v b) (h : ∀ v ∈ V, ∃ a, P v a) :
    ∃ a, ∀ v ∈ V, P v a := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v V _ ih =>
    obtain ⟨a, ha⟩ := h v (Finset.mem_insert_self v V)
    obtain ⟨b, hb⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    refine ⟨max a b, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hmono _ _ _ (le_max_left _ _) ha
    · exact hmono _ _ _ (le_max_right _ _) (hb w hw)

theorem valued_eq_of_near {x y : Kv v} {k : ℤ} (hk : Valued.v x = exp (-k))
    (h : VDeep v (k + 1) (y - x)) : Valued.v y = exp (-k) := by
  have hlt : Valued.v (y - x) < Valued.v x := by
    rw [hk]; exact lt_of_le_of_lt h (exp_lt_exp.2 (by omega))
  rw [← hk, ← Valuation.map_add_eq_of_lt_left _ hlt, add_sub_cancel]

theorem ev_valued {x₀ : Kv v} {k : ℤ} (hk : Valued.v x₀ = exp (-k)) :
    Ev ((depL v).nb x₀) fun x ↦ Valued.v x = exp (-k) :=
  ⟨(k + 1).toNat, fun _ hx ↦ valued_eq_of_near hk (vd_mono hx (by omega))⟩

end

end CountPart.Mv
