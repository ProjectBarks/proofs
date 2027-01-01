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

public import TernaryKernel.Moving.Alg

/-! # Continuity at a place -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel WithZero CoreLib OrbitLib
open scoped Matrix

variable {Z : Setup} {v : Place}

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
def depQ : Dep ℚ where
  d n q := VDeep v n (q : Kv v)
  zero n := by simpa using vdeep_zero n
  add h h' := by push_cast; exact VDeep.add h h'
  neg h := by push_cast; exact VDeep.neg h
  mono h h' := VDeep.mono h h'
  bd q := exists_vdeep _

/-- Depth of an element of `K` at `v`. -/
def KD (v : Place) (n : ℤ) (x : Z.K) : Prop := QDp n (Z.loc v x)

/-- Depth of a matrix over `K` at `v`. -/
def GD (v : Place) (n : ℤ) (A : M3 Z.K) : Prop := LDp n (A.map (Z.loc v))

theorem kd_iff {n : ℤ} {x : Z.K} : KD v n x ↔ VDeep v n x.re ∧ VDeep v n x.im := by
  simp [KD, QDp]

variable (Z v) in
def depK : Dep Z.K where
  d := KD v
  zero n := by simpa [KD] using qdp_zero n
  add h h' := by rw [KD, map_add]; exact QDp.add h h'
  neg h := by rw [KD, map_neg]; exact QDp.neg h
  mono h h' := QDp.mono h h'
  bd x := by
    obtain ⟨k, hk⟩ := exists_vdeep (x.re : Kv v)
    obtain ⟨l, hl⟩ := exists_vdeep (x.im : Kv v)
    exact ⟨k + l, kd_iff.2 ⟨VDeep.mono hk (by omega), VDeep.mono hl (by omega)⟩⟩

theorem KD.mul {m n : ℤ} {x y : Z.K} (h : KD v m x) (h' : KD v n y) : KD v (m + n) (x * y) := by
  rw [KD, map_mul]; exact QDp.mul h h'

theorem GD.mul {m n : ℤ} {x y : M3 Z.K} (h : GD v m x) (h' : GD v n y) :
    GD v (m + n) (x * y) := by
  rw [GD, Matrix.map_mul]; exact LDp.mul h h'

theorem GD.mul' {x y : M3 Z.K} (h : GD v 0 x) (h' : GD v 0 y) : GD v 0 (x * y) := by
  simpa using h.mul h'

theorem GD.smul {m n : ℤ} {c : Z.K} {x : M3 Z.K} (h : KD v m c) (h' : GD v n x) :
    GD v (m + n) (c • x) := fun i j ↦ KD.mul h (h' i j)

theorem gd_one : GD v 0 (1 : M3 Z.K) := by
  rw [GD, Matrix.map_one _ (map_zero _) (map_one _)]; exact ldp_one

theorem GD.pow {x : M3 Z.K} (h : GD v 0 x) (n : ℕ) : GD v 0 (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gd_one
  | succ n ih => rw [pow_succ]; exact ih.mul' h

theorem GD.det {x : M3 Z.K} (h : GD v 0 x) : KD v 0 x.det := by
  let B : M3 (Ov v Z.δ) := Matrix.of fun i j ↦ ⟨x.map (Z.loc v) i j, h i j⟩
  have hB : (Ov v Z.δ).subtype.mapMatrix B = x.map (Z.loc v) := rfl
  rw [KD, ← det_map', ← hB, ← RingHom.map_det]
  exact B.det.2

variable (Z v) in
def depG : Dep (M3 Z.K) where
  d := GD v
  zero n := fun _ _ ↦ (depK Z v).zero n
  add h h' := fun i j ↦ (depK Z v).add (h i j) (h' i j)
  neg h := fun i j ↦ (depK Z v).neg (h i j)
  mono h h' := LDp.mono h h'
  bd x := by
    choose k hk using fun p : Fin 3 × Fin 3 ↦ (depK Z v).bd (x p.1 p.2)
    exact ⟨Finset.univ.sup k, fun i j ↦ QDp.mono (hk (i, j))
      (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (f := k) (Finset.mem_univ _))))⟩

theorem mem_Ksub_toLoc (hv : v ≠ Z.p) {n : ℕ} {g : Z.G} :
    Z.toLoc v g ∈ Ksub v Z n ↔ GD v n (mat g - 1) := by
  rw [mem_Ksub, GD, map_sub_one, ← lval_toLoc hv]

theorem gd_of_inv_mul (hv : v ≠ Z.p) {n : ℕ} {c g : Z.G} (hc : Z.toLoc v c ∈ Ksub v Z 0)
    (h : (Z.toLoc v c)⁻¹ * Z.toLoc v g ∈ Ksub v Z n) : GD v n (mat g - mat c) := by
  have hc' : GD v 0 (mat c) := by
    have := mem_Ksub0.1 hc; rwa [show mat (Z.toLoc v c) = _ from lval_toLoc hv c] at this
  rw [← map_inv, ← map_mul, mem_Ksub_toLoc hv, mat_mul] at h
  have := hc'.mul h
  rwa [zero_add, mul_sub, mul_one, ← mul_assoc, mat_mul_inv, one_mul] at this

theorem inv_mul_of_gd (hv : v ≠ Z.p) {n : ℕ} {c g : Z.G} (hc : Z.toLoc v c ∈ Ksub v Z 0)
    (h : GD v n (mat g - mat c)) : (Z.toLoc v c)⁻¹ * Z.toLoc v g ∈ Ksub v Z n := by
  refine inv_mul_mem_Ksub (mem_Ksub0.1 hc) ?_
  rw [show mat (Z.toLoc v c) = _ from lval_toLoc hv c,
    show mat (Z.toLoc v g) = _ from lval_toLoc hv g, ← Matrix.map_sub _ (map_sub _)]
  exact h

/-! ### Inversion -/

theorem valued_eq_of_near {x y : Kv v} {k : ℤ} (hx : Valued.v x = exp (-k))
    (h : VDeep v (k + 1) (y - x)) : Valued.v y = exp (-k) := by
  have : Valued.v (y - x) < Valued.v x := by
    rw [hx]; exact lt_of_le_of_lt h (exp_lt_exp.2 (by omega))
  rw [← add_sub_cancel x y, Valuation.map_add_eq_of_lt_left _ this, hx]

theorem ev_valued {x₀ : Kv v} {k : ℤ} (hk : Valued.v x₀ = exp (-k)) :
    Ev (fun n (x : Kv v) ↦ VDeep v n (x - x₀)) fun x ↦ Valued.v x = exp (-k) :=
  ⟨(k + 1).toNat, fun _ hx ↦ valued_eq_of_near hk (VDeep.mono hx (by omega))⟩

theorem inv_near {x₀ : Kv v} (h : x₀ ≠ 0) (n : ℕ) : ∃ m : ℕ, ∀ x : Kv v, VDeep v m (x - x₀) →
    VDeep v n (x⁻¹ - x₀⁻¹) := by
  obtain ⟨k, hk⟩ := exists_valued_eq h
  obtain ⟨m, hm⟩ := ev_valued hk
  refine ⟨max m (n + 2 * k).toNat, fun x hx ↦ ?_⟩
  have hx' : Valued.v x = exp (-k) := hm x (VDeep.mono hx (Int.ofNat_le.2 (le_max_left _ _)))
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx'; exact exp_ne_zero hx'.symm
  have hd : VDeep v (k + (k + n)) (x - x₀) :=
    VDeep.mono hx (le_trans (by omega) (Int.ofNat_le.2 (le_max_right m (n + 2 * k).toNat)))
  have e : x - x₀ = x * (x₀ * -(x⁻¹ - x₀⁻¹)) := by field_simp; ring
  rw [e, vdeep_mul_of_eq hx', vdeep_mul_of_eq hk] at hd
  simpa using VDeep.neg hd

theorem cn_invQ {x₀ : ℚ} (h : x₀ ≠ 0) : Cn (depQ v) (depQ v) x₀ fun x ↦ x⁻¹ := fun n ↦ by
  obtain ⟨m, hm⟩ := inv_near (v := v) (Rat.cast_ne_zero.2 h) n
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx' : VDeep v m ((x - x₀ : ℚ) : Kv v) := hx
  rw [Rat.cast_sub] at hx'
  change VDeep v n ((x⁻¹ - x₀⁻¹ : ℚ) : Kv v)
  rw [Rat.cast_sub, Rat.cast_inv, Rat.cast_inv]
  exact hm _ hx'

/-- The norm of `K`. -/
def nrK (x : Z.K) : ℚ := x.re * x.re + Z.δ * (x.im * x.im)

theorem inv_eq (x : Z.K) : x⁻¹ = ((nrK x)⁻¹ : ℚ) • cjQ x := by
  have e : QuadraticAlgebra.norm x = nrK x := by rw [QuadraticAlgebra.norm_def, nrK]; ring
  change (QuadraticAlgebra.norm x)⁻¹ • star x = _
  rw [e]; congr 1; ext <;> simp

theorem nrK_ne {x : Z.K} (h : x ≠ 0) : nrK x ≠ 0 := fun h0 ↦ h (by
  have := inv_inv x
  rw [inv_eq x, h0] at this; simpa using this.symm)

theorem kd_smulQ {m n : ℤ} {q : ℚ} {x : Z.K} (h : VDeep v m (q : Kv v)) (h' : KD v n x) :
    KD v (m + n) (q • x) := by
  rw [kd_iff] at *
  simpa using And.intro (VDeep.mul h h'.1) (VDeep.mul h h'.2)

theorem KD.cj {n : ℤ} {x : Z.K} (h : KD v n x) : KD v n (cjQ x) := by
  rw [kd_iff] at *; simpa using And.intro h.1 (VDeep.neg h.2)

theorem cn_invK {x₀ : Z.K} (h : x₀ ≠ 0) : Cn (depK Z v) (depK Z v) x₀ fun x ↦ x⁻¹ := by
  have hre : Cn (depK Z v) (depQ v) x₀ fun x ↦ x.re := fun n ↦ ⟨n, fun x hx ↦ (kd_iff.1 hx).1⟩
  have him : Cn (depK Z v) (depQ v) x₀ fun x ↦ x.im := fun n ↦ ⟨n, fun x hx ↦ (kd_iff.1 hx).2⟩
  have mulQ : ∀ {f g : Z.K → ℚ}, Cn (depK Z v) (depQ v) x₀ f → Cn (depK Z v) (depQ v) x₀ g →
      Cn (depK Z v) (depQ v) x₀ fun x ↦ f x * g x := fun hf hg ↦
    Cn.bilin (· * ·) (fun _ _ _ _ ↦ by ring)
      (fun h h' ↦ by change VDeep v _ ((_ : ℚ) : Kv v); rw [Rat.cast_mul]; exact VDeep.mul h h')
      hf hg
  have hn : Cn (depK Z v) (depQ v) x₀ nrK :=
    (mulQ hre hre).add (mulQ (Cn.const _) (mulQ him him))
  have hcj : Cn (depK Z v) (depK Z v) x₀ fun x ↦ cjQ x := fun n ↦ ⟨n, fun x hx ↦ by
    change KD v n (cjQ x - cjQ x₀); rw [← map_sub]; exact KD.cj hx⟩
  have := Cn.bilin (η := depK Z v) (· • ·) (fun _ _ _ _ ↦ by rw [sub_smul, smul_sub]; ring)
    (fun h h' ↦ kd_smulQ h h') (Cn.comp (f := nrK) (cn_invQ (nrK_ne h)) hn) hcj
  exact this.congr fun x ↦ (inv_eq x).symm

theorem ev_ne_zeroK {x₀ : Z.K} (h : x₀ ≠ 0) : Ev ((depK Z v).nb x₀) fun x ↦ x ≠ 0 := by
  obtain ⟨k, hk⟩ := (depK Z v).bd x₀⁻¹
  refine ⟨k + 1, fun x hx h0 ↦ ?_⟩
  subst h0
  have h1 : KD v ((k + 1 : ℕ) + -(k : ℤ)) ((0 - x₀) * x₀⁻¹) := KD.mul hx hk
  rw [zero_sub, neg_mul, mul_inv_cancel₀ h] at h1
  have h2 : VDeep v 1 (((-1 : Z.K).re : ℚ) : Kv v) :=
    (kd_iff.1 (QDp.mono h1 (show (1 : ℤ) ≤ _ by omega))).1
  have h3 : VDeep v 1 (1 : Kv v) := by simpa [QuadraticAlgebra.re_one] using VDeep.neg h2
  exact not_vdeep_one (map_one _) h3

/-! ### Continuity of matrix operations -/

section
variable {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f g : A → M3 Z.K} {r s : A → Z.K}

theorem Cn.mulG (hf : Cn δ (depG Z v) x₀ f) (hg : Cn δ (depG Z v) x₀ g) :
    Cn δ (depG Z v) x₀ fun x ↦ f x * g x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by noncomm_ring) (fun h h' ↦ GD.mul h h') hf hg

theorem Cn.mulK (hf : Cn δ (depK Z v) x₀ r) (hg : Cn δ (depK Z v) x₀ s) :
    Cn δ (depK Z v) x₀ fun x ↦ r x * s x :=
  Cn.bilin (· * ·) (fun _ _ _ _ ↦ by ring) (fun h h' ↦ KD.mul h h') hf hg

theorem Cn.smulG (hf : Cn δ (depK Z v) x₀ r) (hg : Cn δ (depG Z v) x₀ g) :
    Cn δ (depG Z v) x₀ fun x ↦ r x • g x :=
  Cn.bilin (· • ·) (fun _ _ _ _ ↦ by rw [sub_smul, smul_sub]; abel)
    (fun h h' ↦ GD.smul h h') hf hg

theorem Cn.trG (hf : Cn δ (depG Z v) x₀ f) : Cn δ (depK Z v) x₀ fun x ↦ tr3 (f x) :=
  Cn.of_loss (f := tr3) 0 (fun n x hx ↦ by
    rw [show tr3 x - tr3 (f x₀) = tr3 (x - f x₀) by simp [tr3]; ring, Nat.cast_zero, sub_zero]
    exact (depK Z v).add ((depK Z v).add (hx 0 0) (hx 1 1)) (hx 2 2)) |> fun h ↦ Cn.comp h hf

theorem Cn.powG (hf : Cn δ (depG Z v) x₀ f) (n : ℕ) : Cn δ (depG Z v) x₀ fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depG Z v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulG hf

theorem Cn.powK (hf : Cn δ (depK Z v) x₀ r) (n : ℕ) : Cn δ (depK Z v) x₀ fun x ↦ r x ^ n := by
  induction n with
  | zero => simpa using Cn.const (δ := δ) (x₀ := x₀) (ε := depK Z v) 1
  | succ n ih => simpa only [pow_succ] using ih.mulK hf

theorem Cn.mdG (hf : Cn δ (depG Z v) x₀ f) : Cn δ (depK Z v) x₀ fun x ↦ md3 (f x) :=
  (Cn.const _).mulK ((hf.trG.powK 2).sub (hf.powG 2).trG)

theorem Cn.dtG (hf : Cn δ (depG Z v) x₀ f) : Cn δ (depK Z v) x₀ fun x ↦ dt3 (f x) :=
  (Cn.const _).mulK ((((hf.trG.powK 3).sub (((Cn.const _).mulK (hf.trG.mulK (hf.powG 2).trG)))).add
    ((Cn.const _).mulK (hf.powG 3).trG)))

theorem Cn.cofG (hf : Cn δ (depG Z v) x₀ f) : Cn δ (depG Z v) x₀ fun x ↦ cof (f x) :=
  ((hf.powG 2).sub (hf.trG.smulG hf)).add (hf.mdG.smulG (Cn.const _))

theorem Cn.invK (hf : Cn δ (depK Z v) x₀ r) (h : r x₀ ≠ 0) : Cn δ (depK Z v) x₀ fun x ↦ (r x)⁻¹ :=
  Cn.comp (f := r) (cn_invK h) hf

theorem Cn.miG (hf : Cn δ (depG Z v) x₀ f) (h : (f x₀).det ≠ 0) :
    Cn δ (depG Z v) x₀ fun x ↦ mi (f x) :=
  (hf.dtG.invK (by rwa [dt3_eq])).smulG hf.cofG

theorem Cn.adjG (hf : Cn δ (depG Z v) x₀ f) : Cn δ (depG Z v) x₀ fun x ↦ adj (f x) := by
  have : Cn δ (depG Z v) x₀ fun x ↦ ((f x).map cjQ)ᵀ := fun n ↦ (hf n).mono fun x hx i j ↦ by
    change KD v n (cjQ (f x j i) - cjQ (f x₀ j i)); rw [← map_sub]; exact KD.cj (hx j i)
  exact ((Cn.const _).mulG this).mulG (Cn.const _)

theorem det_adj_ne {B : M3 Z.K} (h : B.det ≠ 0) : (adj B).det ≠ 0 := by
  rw [det_adj]; exact fun h0 ↦ h (by simpa using congrArg cjQ h0)

theorem Cn.phiG (hf : Cn δ (depG Z v) x₀ f) (h : (f x₀).det ≠ 0) :
    Cn δ (depG Z v) x₀ fun x ↦ phiM (f x) := by
  have hu := hf.mulG (hf.adjG.miG (det_adj_ne h))
  have hd : dt3 (f x₀ * mi (adj (f x₀))) ≠ 0 := by
    rw [dt3_eq, Matrix.det_mul]
    refine mul_ne_zero h fun h0 ↦ ?_
    have := congrArg Matrix.det (mul_mi (det_adj_ne h))
    rw [Matrix.det_mul, h0] at this; simp at this
  exact (hu.dtG.invK hd).smulG (hu.powG 3)

theorem Cn.q3G (a b c : Z.K) (hf : Cn δ (depG Z v) x₀ f) :
    Cn δ (depG Z v) x₀ fun x ↦ q3 a b c (f x) :=
  ((Cn.const _).add ((Cn.const b).smulG hf)).add ((Cn.const c).smulG (hf.powG 2))

/-- Near a point where `f` is invertible, `f` stays invertible and `phiM f` stays close. -/
theorem ev_phi (hf : Cn δ (depG Z v) x₀ f) (h : (f x₀).det ≠ 0) (n : ℕ) :
    Ev (δ.nb x₀) fun x ↦ (f x).det ≠ 0 ∧ GD v n (phiM (f x) - phiM (f x₀)) :=
  ((Ev.pre (f := fun x ↦ dt3 (f x)) hf.dtG (ev_ne_zeroK (x₀ := dt3 (f x₀)) (by rwa [dt3_eq]))).and (δ.anti _)
    (hf.phiG h n)).mono fun _ h ↦ ⟨by simpa [dt3_eq] using h.1, h.2⟩

end

end

end TorusLib.Mv
