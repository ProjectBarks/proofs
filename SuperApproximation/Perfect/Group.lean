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

public import SuperApproximation.Adjoint.Good
public import SuperApproximation.Perfect.Lattices

/-!
# Lattices realized by logarithms of group elements

`Rz f V H a E x` says that `p^a x` is, up to `E` further digits, the logarithm of an element
of `H` of depth `a`.
-/

@[expose] public section

set_option linter.all false

open Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_add sc_sub sc_neg sc_nat dp_plog dp_pexp pexp_plog
  plog_pexp plog_one plog_mul plog_comm dp_mul_sub_one dp_comm_sub_one dp_neg_mul_iff
  br_sc_left br_sc_right sc_sc_neg sc_neg_sc)
open Calculus.Ad
open scoped commutatorElement

namespace ModelSetup.PO

noncomputable section

variable {p d : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

theorem pw_eq_sc (c : ℕ) (x : PMat p d) : pw c x = sc c x := by rw [pw, sc, zpow_natCast]

theorem sc_add_nat (a b : ℕ) (x : PMat p d) : sc (a + b : ℕ) x = sc a (sc b x) := by
  rw [sc_sc]; push_cast; rfl

theorem dp_sc_of {a : ℕ} {i j : ℤ} {x : PMat p d} (h : Dp i x) (hj : j ≤ a + i) : Dp j (sc a x) :=
  (dp_sc.2 h).mono hj

theorem dp_of_sc {a : ℕ} {i j : ℤ} {x : PMat p d} (h : Dp j (sc a x)) (hj : a + i ≤ j) : Dp i x :=
  dp_sc.1 (h.mono hj)

theorem dp_unsc {a : ℕ} {i j : ℤ} {x : PMat p d} (h : Dp j x) (hj : a + i ≤ j) :
    Dp i (sc (-a) x) := (dp_sc.2 h).mono (by omega)

theorem sc_mem {V : Submodule ℚ_[p] (PMat p d)} (i : ℤ) {x : PMat p d} (h : x ∈ V) : sc i x ∈ V :=
  V.smul_mem _ h

variable (f : G →* PMat p d)

/-- `g` has depth `a`. -/
def Dg (a : ℕ) (g : G) : Prop := Dp a (f g - 1)

/-- The logarithm of `g`. -/
abbrev lg (g : G) : PMat p d := plog (f g)

/-- An integral representation whose deep logarithms lie in the Lie algebra `V`. -/
structure Rep (V : Submodule ℚ_[p] (PMat p d)) : Prop where
  int : ∀ g, Dp 0 (f g)
  log : ∀ g, Dg f 2 g → lg f g ∈ V
  lie : ∀ x ∈ V, ∀ y ∈ V, br x y ∈ V

variable {f} {g h : G} {a b E : ℕ} {V : Submodule ℚ_[p] (PMat p d)}

theorem f_mul_inv (g : G) : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem f_inv_mul (g : G) : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem Dg.mono (hg : Dg f a g) (h : b ≤ a) : Dg f b g := Dp.mono hg (by omega)
theorem Dg.mul (hg : Dg f a g) (hh : Dg f a h) : Dg f a (g * h) := by
  unfold Dg; rw [map_mul]; exact dp_mul_sub_one (by omega) hg hh
theorem Dg.one (a : ℕ) : Dg f a 1 := by unfold Dg; rw [map_one, sub_self]; exact Dp.zero _
theorem Dg.pow (hg : Dg f a g) (n : ℕ) : Dg f a (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Dg.one a
  | succ n ih => rw [pow_succ]; exact ih.mul hg
theorem Dg.dl (ha : 2 ≤ a) (hg : Dg f a g) : Dp a (lg f g) := dp_plog (by omega) hg
theorem Dg.ex (hg : Dg f 2 g) : pexp (lg f g) = f g := pexp_plog hg
theorem Dg.of_lg (hb : 2 ≤ b) (hg : Dg f 2 g) (h : Dp b (lg f g)) : Dg f b g := by
  unfold Dg; rw [← hg.ex]; exact dp_pexp (by omega) h

theorem lg_one : lg f 1 = 0 := by rw [lg, map_one, plog_one]

theorem lg_mul (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : Dg f a g) (hh : Dg f b h) :
    Dp (a + b - 2 : ℕ) (lg f (g * h) - (lg f g + lg f h)) := by
  have := plog_mul (by omega) (by omega) (hg.dl ha) (hh.dl hb)
  rw [(hg.mono ha).ex, (hh.mono hb).ex] at this
  rw [lg, map_mul]; exact this.mono (by omega)

theorem f_inv (hg : Dg f 2 g) : f g⁻¹ = pexp (-lg f g) := by
  calc f g⁻¹ = f g⁻¹ * (f g * pexp (-lg f g)) := by
        rw [← hg.ex, Calculus.pexp_mul_neg (hg.dl le_rfl), mul_one]
    _ = _ := by rw [← mul_assoc, f_inv_mul, one_mul]

theorem lg_inv (hg : Dg f 2 g) : lg f g⁻¹ = -lg f g := by
  rw [lg, f_inv hg, plog_pexp (hg.dl le_rfl).neg]

theorem dg_inv_mul_iff (hg : Dg f 2 g) (hh : Dg f 2 h) :
    Dg f b (g⁻¹ * h) ↔ Dp b (lg f h - lg f g) := by
  rw [← dp_neg_mul_iff (hg.dl le_rfl) (hh.dl le_rfl), hh.ex, ← f_inv hg, Dg, map_mul]

theorem lg_pow (hg : Dg f 2 g) (n : ℕ) : lg f (g ^ n) = (n : ℚ_[p]) • lg f g := by
  rw [Nat.cast_smul_eq_nsmul, lg, map_pow, plog_pow hg]

theorem pow_sc' (ha : 2 ≤ a) (hg : Dg f a g) (k : ℕ) :
    Dg f (k + a) (g ^ p ^ k) ∧ lg f (g ^ p ^ k) = sc k (lg f g) := by
  have e : lg f (g ^ p ^ k) = sc k (lg f g) := by
    rw [lg_pow (hg.mono ha), Nat.cast_smul_eq_nsmul, sc_nat]
  exact ⟨Dg.of_lg (by omega) ((hg.mono ha).pow _) (e ▸ dp_sc_of (hg.dl ha) (by omega)), e⟩

theorem Rep.inv (R : Rep f V) (hg : Dg f a g) : Dg f a g⁻¹ := by
  have : f g⁻¹ - 1 = f g⁻¹ * -(f g - 1) := by
    rw [mul_neg, mul_sub, f_inv_mul, mul_one, neg_sub]
  unfold Dg; rw [this]; exact (R.int _).mul' (Dp.neg hg) (by omega)

theorem Rep.comm (R : Rep f V) (hg : Dg f a g) (hh : Dg f b h) : Dg f (a + b) ⁅g, h⁆ := by
  unfold Dg; rw [commutatorElement_def, map_mul, map_mul, map_mul]
  exact (dp_comm_sub_one hg hh (f_mul_inv g) (f_mul_inv h) (R.int _) (R.int _)).mono (by omega)

theorem lg_comm (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : Dg f a g) (hh : Dg f b h) :
    Dp (a + b + min a b - 4 : ℕ) (lg f ⁅g, h⁆ - br (lg f g) (lg f h)) := by
  have := plog_comm (by omega) (by omega) (hg.dl ha) (hh.dl hb)
  rw [(hg.mono ha).ex, (hh.mono hb).ex, ← f_inv (hg.mono ha), ← f_inv (hh.mono hb)] at this
  rw [lg, commutatorElement_def, map_mul, map_mul, map_mul]
  exact this.mono (by omega)

theorem Rep.conj (R : Rep f V) (ha : 2 ≤ a) (hh : Dg f a h) (g : G) :
    Dg f a (g * h * g⁻¹) ∧ lg f (g * h * g⁻¹) = f g * lg f h * f g⁻¹ := by
  simp only [Dg, lg, map_mul]
  exact ⟨dp_conj (f_mul_inv g) (R.int g) (R.int _) hh,
    plog_conj (f_mul_inv g) (f_inv_mul g) (R.int g) (R.int _) (hh.mono ha)⟩

/-! ### Realized lattices -/

variable (f V) in
/-- `p^a x` is the logarithm of an element of `H` of depth `a`, up to `E` more digits. -/
def Rz (H : Subgroup G) (a E : ℕ) (x : PMat p d) : Prop :=
  x ∈ V ∧ Dp 0 x ∧ ∃ g ∈ H, Dg f a g ∧ Dp (a + E : ℕ) (lg f g - sc a x)

variable {H H' K : Subgroup G} {x y : PMat p d}

theorem Rz.shift (ha : 2 ≤ a) (h : Rz f V H a E x) (k : ℕ) : Rz f V H (k + a) E x := by
  obtain ⟨hx, h0, g, hg, hd, e⟩ := h
  obtain ⟨h1, h2⟩ := pow_sc' ha hd k
  exact ⟨hx, h0, _, pow_mem hg _, h1, by
    rw [h2, sc_add_nat, ← sc_sub]; exact dp_sc_of e (by omega)⟩

theorem Rz.shift' (ha : 2 ≤ a) (h : Rz f V H a E x) (hab : a ≤ b) : Rz f V H b E x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hab; exact h.shift ha k

theorem Rz.comm (R : Rep f V) (hE : E + 4 ≤ a) (hE' : E + 4 ≤ b) (hK : ∀ g ∈ H, ∀ h ∈ H', ⁅g, h⁆ ∈ K)
    (hx : Rz f V H a E x) (hy : Rz f V H' b E y) : Rz f V K (a + b) E (br x y) := by
  obtain ⟨x1, x2, g, g1, g2, g3⟩ := hx
  obtain ⟨y1, y2, h, h1, h2, h3⟩ := hy
  refine ⟨R.lie _ x1 _ y1, (Dp.br x2 y2).mono (by omega), _, hK g g1 h h1, R.comm g2 h2, ?_⟩
  have e1 := (lg_comm (by omega) (by omega) g2 h2).mono (j := (a + b + E : ℕ)) (by omega)
  have e2 := (Dp.br g3 (h2.dl (by omega))).mono (j := (a + b + E : ℕ)) (by omega)
  have e3 := (Dp.br (dp_sc_of (a := a) x2 le_rfl) h3).mono (j := (a + b + E : ℕ)) (by omega)
  rw [sc_add_nat, ← br_sc_right, ← br_sc_left]
  rw [Calculus.br_sub_left] at e2
  rw [Calculus.br_sub_right] at e3
  exact (e1.trans e2).trans e3

variable (f V) in
/-- The lattice of realized elements. -/
def rz (H : Subgroup G) (a E : ℕ) (hE : E + 4 ≤ a) : AddSubgroup (PMat p d) where
  carrier := {x | Rz f V H a E x}
  zero_mem' := ⟨zero_mem _, Dp.zero _, 1, one_mem _, Dg.one a, by
    rw [lg_one, Calculus.sc_zero', sub_self]; exact Dp.zero _⟩
  add_mem' := by
    rintro x y ⟨x1, x2, g, g1, g2, g3⟩ ⟨y1, y2, h, h1, h2, h3⟩
    refine ⟨add_mem x1 y1, x2.add y2, _, mul_mem g1 h1, g2.mul h2, ?_⟩
    rw [sc_add]
    refine ((lg_mul (by omega) (by omega) g2 h2).mono (by omega)).trans ?_
    rw [add_sub_add_comm]; exact g3.add h3
  neg_mem' := by
    rintro x ⟨x1, x2, g, g1, g2, g3⟩
    have g4 : Dg f 2 g := g2.mono (by omega)
    refine ⟨neg_mem x1, x2.neg, _, inv_mem g1, Dg.of_lg (by omega) ?_ ?_, ?_⟩
    · unfold Dg; rw [f_inv g4]; exact dp_pexp le_rfl (g4.dl le_rfl).neg
    · rw [lg_inv g4]; exact (g2.dl (by omega)).neg
    · rw [lg_inv g4, sc_neg, neg_sub_neg]; exact g3.symm

theorem mem_rz {hE : E + 4 ≤ a} : x ∈ rz f V H a E hE ↔ Rz f V H a E x := Iff.rfl

theorem cl_rz (hE : E + 4 ≤ a) : Cl V (rz f V H a E hE) where
  mem x hx := hx.1
  int x hx := hx.2.1
  smul r hr x := by
    rintro ⟨x1, x2, g, g1, g2, g3⟩
    obtain ⟨n, hn⟩ := exists_nat_ds hr E
    refine ⟨V.smul_mem _ x1, (ds_smul_dp hr x2).mono (by omega), _, pow_mem g1 n, g2.pow n, ?_⟩
    rw [lg_pow (g2.mono (by omega))]
    have e1 : Dp (a + E : ℕ) ((n : ℚ_[p]) • (lg f g - sc a x)) :=
      (ds_smul_dp (Ds.nat n) g3).mono (by omega)
    have e2 := (ds_smul_dp hn.neg (dp_sc_of (a := a) x2 le_rfl)).mono (j := (a + E : ℕ)) (by omega)
    rw [smul_sub] at e1
    rw [neg_sub, sub_smul] at e2
    have : sc a (r • x) = r • sc a x := smul_comm _ _ _
    rw [this]; exact e1.trans e2

/-- The realized family at depths `(w+1) b`. -/
def rzLat {Γ : Subgroup (GL (Fin d) ℚ)} {f : Γ →* PMat p d} (R : Rep f (sp p (lieQ Γ)))
    (hf : ∀ g : Γ, f g = tp p ((g : GL (Fin d) ℚ) : QMat d)) (b E : ℕ) (hE : E + 4 ≤ b) :
    Lat Γ p where
  A w := rz f (sp p (lieQ Γ)) ⊤ (w * b + b) E (by omega)
  cl w := cl_rz _
  mono i j hij x hx := Rz.shift' (by omega) hx (by have := Nat.mul_le_mul_right b hij; omega)
  ad w g hg x := by
    rintro ⟨x1, x2, h, -, h2, h3⟩
    obtain ⟨c1, c2⟩ := R.conj (by omega) h2 ⟨g, hg⟩
    have e : ∀ z : PMat p d, adp g z = f ⟨g, hg⟩ * z * f (⟨g, hg⟩ : Γ)⁻¹ := fun z => by
      rw [hf, hf]; rfl
    refine ⟨adp_sp (fun _ => AdQ_mem hg) x1, ?_, _, trivial, c1, ?_⟩
    · rw [e]; exact (((R.int _).mul x2).mul (R.int _)).mono (by omega)
    · rw [c2, e]
      have := (((R.int ⟨g, hg⟩).mul h3).mul (R.int (⟨g, hg⟩ : Γ)⁻¹)).mono
        (j := (w * b + b + E : ℕ)) (by omega)
      rwa [mul_sub, sub_mul, sc, mul_smul_comm, smul_mul_assoc] at this
  brk i j x hx y hy := by
    have := Rz.comm (K := ⊤) R (by omega) (by omega) (fun _ _ _ _ => trivial) hx hy
    rwa [show i * b + b + (j * b + b) = (i + j + 1) * b + b by ring] at this

/-! ### Successive approximation -/

variable (f V) in
/-- Every remainder of depth `b ≥ a` is improved by an element of `H` of depth `b - l`. -/
def Stp (H : Subgroup G) (a l : ℕ) : Prop :=
  ∀ b : ℕ, a ≤ b → ∀ r ∈ V, Dp b r → ∃ h ∈ H, Dg f (b - l) h ∧ Dp (b + 1 : ℕ) (r - lg f h)

/-- A realized lattice filling `V` with loss `c` gives steps. -/
theorem stp_of_rz {c : ℕ} (hE : c + 1 ≤ E) (ha : 2 ≤ a)
    (h : ∀ x ∈ V, Dp 0 x → Rz f V H a E (pw c x)) : Stp f V H (a + c) c := by
  intro b hb r hr hd
  obtain ⟨k, rfl⟩ : ∃ k, b = k + a + c := ⟨b - (a + c), by omega⟩
  have h1 : Dp 0 (sc (-(k + a + c : ℕ)) r) := dp_unsc hd (by omega)
  obtain ⟨-, -, g, g1, g2, g3⟩ := (h _ (sc_mem _ hr) h1).shift ha k
  rw [pw_eq_sc, ← sc_add_nat, sc_sc_neg] at g3
  exact ⟨g, g1, g2.mono (by omega), (g3.mono (by omega)).symm⟩

theorem Stp.mono {l : ℕ} (h : Stp f V H a l) (hab : a ≤ b) : Stp f V H b l :=
  fun n hn => h n (hab.trans hn)

theorem Stp.fill (R : Rep f V) {l : ℕ} (hS : Stp f V H a l) (ha : 2 * l + 3 ≤ a) {t : PMat p d}
    (htV : t ∈ V) (ht : Dp a t) (n : ℕ) :
    ∃ g ∈ H, Dg f (a - l) g ∧ Dp (a + n : ℕ) (t - lg f g) := by
  induction n with
  | zero => exact ⟨1, one_mem _, Dg.one _, by simpa [lg_one] using ht⟩
  | succ n ih =>
    obtain ⟨g, g1, g2, g3⟩ := ih
    obtain ⟨h, h1, h2, h3⟩ := hS (a + n) (by omega) _
      (sub_mem htV (R.log g (g2.mono (by omega)))) g3
    refine ⟨g * h, mul_mem g1 h1, g2.mul (h2.mono (by omega)), ?_⟩
    have := (lg_mul (by omega) (by omega) g2 h2).mono (j := (a + (n + 1) : ℕ)) (by omega)
    have h4 : Dp (a + (n + 1) : ℕ) (t - lg f g - lg f h) := h3.mono (by omega)
    convert h4.sub this using 1; abel

end

end ModelSetup.PO
