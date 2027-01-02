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

public import ThinPart.Shared.Level
public import ThinPart.LieArith.Reg

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # Complex functions of bounded degree on the ambient group -/

open Shared GapTheory
open OrbitGeom (locRep Pl)

/-- The slot matrix. -/
abbrev SlotM (A : Amb) := Matrix (SlotI (Fin A.n)) (SlotI (Fin A.n)) ℝ

variable (A : Amb) in
/-- Complex functions on `G` of degree at most `q`. -/
def pf (q : ℕ) : Submodule ℂ (A.G → ℂ) :=
  Submodule.span ℂ {f | ∃ l : Fin q → SlotM A →ₗ[ℝ] ℂ,
    f = fun g => ∏ s, l s (slotR (coords A).rep g)}

namespace pf
variable {A : Amb} {q q' : ℕ} {f f' : A.G → ℂ}

theorem gen (l : Fin q → SlotM A →ₗ[ℝ] ℂ) :
    (fun g => ∏ s, l s (slotR (coords A).rep g)) ∈ pf A q := Submodule.subset_span ⟨l, rfl⟩

theorem congr (h : f ∈ pf A q) (e : ∀ g, f g = f' g) : f' ∈ pf A q := funext e ▸ h

theorem mul (h : f ∈ pf A q) (h' : f' ∈ pf A q') : (fun g => f g * f' g) ∈ pf A (q + q') := by
  have : pf A q * pf A q' ≤ pf A (q + q') := by
    rw [pf, pf, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    refine congr (gen (Fin.append l l')) fun g => ?_
    simp [Fin.prod_univ_add]
  exact this (Submodule.mul_mem_mul h h')

theorem const (c : ℂ) : (fun _ => c) ∈ pf A q := by
  have := Submodule.smul_mem _ c (gen (A := A) (q := q) fun _ => slotRConst)
  exact congr this fun g => by simp [slotRConst_apply]

theorem mono (hq : q ≤ q') (h : f ∈ pf A q) : f ∈ pf A q' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact congr (mul h (const (q := d) 1)) fun g => mul_one _

theorem one (l : SlotM A →ₗ[ℝ] ℂ) : (fun g => l (slotR (coords A).rep g)) ∈ pf A 1 :=
  congr (gen fun _ => l) fun g => by simp

theorem sum {ι : Type} (s : Finset ι) {f : ι → A.G → ℂ} (h : ∀ i ∈ s, f i ∈ pf A q) :
    (fun g => ∑ i ∈ s, f i g) ∈ pf A q :=
  congr (Submodule.sum_mem _ h) fun g => by simp

theorem prod {ι : Type} (s : Finset ι) {f : ι → A.G → ℂ} (h : ∀ i ∈ s, f i ∈ pf A q) :
    (fun g => ∏ i ∈ s, f i g) ∈ pf A (s.card * q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congr (const 1) fun g => by simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    exact congr (mul (ih fun j hj => h j (mem_insert_of_mem hj)) (h i (mem_insert_self _ _)))
      fun g => by rw [prod_insert hi, mul_comm]

theorem pow (h : f ∈ pf A q) (n : ℕ) : (fun g => f g ^ n) ∈ pf A (n * q) := by
  simpa using prod (univ : Finset (Fin n)) fun _ _ => h

theorem cmul (c : ℂ) (h : f ∈ pf A q) : (fun g => c * f g) ∈ pf A q :=
  Submodule.smul_mem _ c h

theorem sub (h : f ∈ pf A q) (h' : f' ∈ pf A q) : (fun g => f g - f' g) ∈ pf A q :=
  Submodule.sub_mem _ h h'

theorem det {n : Type} [Fintype n] [DecidableEq n] {M : A.G → Matrix n n ℂ}
    (h : ∀ i j, (fun g => M g i j) ∈ pf A q) :
    (fun g => (M g).det) ∈ pf A (Fintype.card n * q) := by
  have := sum (univ : Finset (Equiv.Perm n)) fun σ _ =>
    cmul ((Equiv.Perm.sign σ : ℤ) : ℂ) (prod univ fun i _ => h (σ i) i)
  rw [card_univ] at this
  exact congr this fun g => by simp [det_apply']

theorem hank {m : ℕ} {s : A.G → ℕ → ℂ} (h : ∀ n < 2 * m, (fun g => s g n) ∈ pf A q) :
    (fun g => LieArith.hank m (s g)) ∈ pf A (m * q) := by
  have := det (M := fun g => Matrix.of fun i j : Fin m => s g (i + j)) fun i j =>
    h _ (by have := i.2; have := j.2; omega)
  rwa [Fintype.card_fin] at this

end pf

/-- Matrix-valued functions of degree at most `q`. -/
def PFM {A : Amb} {D : ℕ} (q : ℕ) (M : A.G → Mat D ℂ) : Prop :=
  ∀ i j, (fun g => M g i j) ∈ pf A q

namespace PFM
variable {A : Amb} {D q q' : ℕ} {M N : A.G → Mat D ℂ}

theorem mul (h : PFM q M) (h' : PFM q' N) : PFM (q + q') fun g => M g * N g := fun i j =>
  pf.sum univ fun l _ => pf.mul (h i l) (h' l j)

theorem pow (h : PFM q M) (n : ℕ) : PFM (n * q) fun g => M g ^ n := by
  induction n with
  | zero => exact fun i j => pf.congr (pf.const ((1 : Mat D ℂ) i j)) fun g => by simp
  | succ n ih =>
    rw [Nat.succ_mul]
    exact fun i j => pf.congr (ih.mul h i j) fun g => by simp only [pow_succ]

theorem trace (h : PFM q M) : (fun g => (M g).trace) ∈ pf A q :=
  pf.sum univ fun i _ => h i i

theorem hgram (h : PFM q M) (m : ℕ) : (fun g => LieArith.hgram m (M g)) ∈ pf A (m * (2 * m * q)) :=
  pf.hank fun n hn => pf.mono (Nat.mul_le_mul_right _ hn.le) (h.pow n).trace

theorem map (h : PFM q M) (L : Mat D ℂ →ₗ[ℂ] Mat D ℂ) : PFM q fun g => L (M g) := fun i j => by
  refine pf.congr (pf.sum (univ : Finset (Fin D × Fin D)) fun p _ =>
    pf.cmul (L (single p.1 p.2 1) i j) (h p.1 p.2)) fun g => ?_
  change _ = L (M g) i j
  conv_rhs => rw [matrix_eq_sum_single (M g)]
  simp only [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, smul_single, smul_eq_mul, mul_one]

end PFM

/-- The degree of the regularity test. -/
def regDeg (m : ℕ) : ℕ := (m + 1) * (2 * (m + 1) * 1) + (m + 1) * (2 * (m + 1) * 1)

theorem pf_regTest {A : Amb} {D : ℕ} {M : A.G → Mat D ℂ} (h : PFM 1 M) (c : Bracket D ℂ)
    (m : ℕ) : (fun g => regTest c m (M g)) ∈ pf A (regDeg m) :=
  pf.mul ((h.map (adL c ∘ₗ lproj c)).hgram _) (h.hgram _)

variable {A : Amb} {P : Arith A}

/-- The block representation at an embedding. -/
abbrev lrep (σ : Pl P.pr) : A.G →* Mat P.D ℂ := locRep (multFree P) σ

theorem pfm_lrep (σ : Pl P.pr) : PFM 1 fun g => lrep σ g := fun i j =>
  pf.congr (pf.one ((entryLinearMap ℝ ℂ i j) ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    toSlot σ)) fun g => by
    simp only [LinearMap.comp_apply, toSlot_apply]; rfl

theorem pf.exists_form {q : ℕ} {f : A.G → ℂ} (h : f ∈ pf A q) :
    ∃ L : Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ →ₗ[ℝ] ℂ,
      ∀ g, L (wordR (coords A).rep q g) = f g := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    exact ⟨cform (ctpow fun s => ccoef (l s)), fun g => by
      change cform _ (tpow fun _ => _) = _
      simp only [cform_ctpow, cform_ccoef]⟩
  | zero => exact ⟨0, fun _ => rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨L, hL⟩ := h; obtain ⟨L', hL'⟩ := h'
    exact ⟨L + L', fun g => by simp [hL, hL']⟩
  | smul c f _ h =>
    obtain ⟨L, hL⟩ := h
    exact ⟨c • L, fun g => by simp [hL]⟩

/-- Escape for a complex function of bounded degree. -/
theorem exists_of_pf (r : Rat P) {q : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : x ∈ r.goodR q R)
    {f : A.G → ℂ} (h : f ∈ pf A q) (hne : ∃ g, f g ≠ 0) :
    ∃ γ : P.Γ, A.disp γ x ≤ lenR A q * R ∧ f γ ≠ 0 := by
  obtain ⟨g₀, h₀⟩ := hne
  obtain ⟨L, hL⟩ := pf.exists_form h
  let lam : ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.mulLeft ℝ (f g₀)⁻¹
  obtain ⟨v, hv, hf⟩ := r.exists_tuple_goodR (ι := Unit) hR hx (f := fun v => lam (f (v ())))
    (fun v i => ⟨lam ∘ₗ L, fun g => by simp [hL]⟩)
    ⟨fun _ => g₀, by
      change ((f g₀)⁻¹ * f g₀).re ≠ 0
      rw [inv_mul_cancel₀ h₀]; simp⟩
  exact ⟨v (), hv (), fun e => hf (by simp [e])⟩

end

end LieArith
