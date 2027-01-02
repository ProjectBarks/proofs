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

public import SuperApproximation.Affine.AdjointForms

/-!
# Non-concentration in `H ⋉ V`
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation Module
open Expansion (sint)

noncomputable section

/-! ### The algebra `envF` -/

section Env

variable {D n : ℕ} {f : QVec D →ₗ[ℚ] QMat n}

theorem fWords_mul {R R' : ℕ} {y z : QMat n} (hy : y ∈ fWords f R) (hz : z ∈ fWords f R') :
    y * z ∈ fWords f (R + R') := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨x', rfl⟩ := hz
  refine ⟨Fin.append x x', ?_⟩
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 2; funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem mul_mem_envF {y z : QMat n} (hy : y ∈ envF f) (hz : z ∈ envF f) : y * z ∈ envF f := by
  have := Submodule.mul_mem_mul hy hz
  rw [envF, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ⟨R, hR, ha⟩, b, ⟨R', -, hb⟩, rfl⟩
  exact ⟨R + R', by omega, fWords_mul ha hb⟩

theorem mem_envF (x : QVec D) : f x ∈ envF f :=
  Submodule.subset_span ⟨1, le_rfl, fun _ => x, by simp⟩

end Env

/-! ### The ambient space -/

/-- Coordinates of `(y, w, c)`. -/
abbrev Amb (n : ℕ) := (Fin n × Fin n) ⊕ Option (Fin n)

/-- The point `(y, w, c)`. -/
def amb {n : ℕ} (y : QMat n) (w : QVec n) (c : ℚ) : Amb n → ℚ
  | .inl ij => y ij.1 ij.2
  | .inr (some i) => w i
  | .inr none => c

def ambM (n : ℕ) : (Amb n → ℚ) →ₗ[ℚ] QMat n where
  toFun x := Matrix.of fun i j => x (.inl (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ambV (n : ℕ) : (Amb n → ℚ) →ₗ[ℚ] QVec n where
  toFun x i := x (.inr (some i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ambC (n : ℕ) : (Amb n → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (.inr none)

def ambL (n : ℕ) : (QMat n × QVec n × ℚ) →ₗ[ℚ] (Amb n → ℚ) where
  toFun x := amb x.1 x.2.1 x.2.2
  map_add' x y := by ext (ij | (_ | i)) <;> rfl
  map_smul' c x := by ext (ij | (_ | i)) <;> rfl

theorem ambM_amb {n : ℕ} (y : QMat n) (w : QVec n) (c : ℚ) : ambM n (amb y w c) = y := rfl
theorem ambV_amb {n : ℕ} (y : QMat n) (w : QVec n) (c : ℚ) : ambV n (amb y w c) = w := rfl
theorem ambC_amb {n : ℕ} (y : QMat n) (w : QVec n) (c : ℚ) : ambC n (amb y w c) = c := rfl

theorem amb_eta {n : ℕ} (x : Amb n → ℚ) : amb (ambM n x) (ambV n x) (ambC n x) = x := by
  ext (ij | (_ | i)) <;> rfl

theorem amb_sub {n : ℕ} (y y' : QMat n) (w w' : QVec n) (c c' : ℚ) :
    amb y w c - amb y' w' c' = amb (y - y') (w - w') (c - c') :=
  (map_sub (ambL n) (y, w, c) (y', w', c')).symm

theorem amb_forall {n : ℕ} {y : QMat n} {w : QVec n} {c : ℚ} {P : ℚ → Prop} :
    (∀ i, P (amb y w c i)) ↔ (∀ i j, P (y i j)) ∧ (∀ i, P (w i)) ∧ P c :=
  ⟨fun h => ⟨fun i j => h (.inl (i, j)), fun i => h (.inr (some i)), h (.inr none)⟩,
    fun h i => by rcases i with (ij | (_ | i)); exacts [h.1 _ _, h.2.2, h.2.1 _]⟩

/-- The blocks of an affine matrix. -/
def blkM (n : ℕ) : QMat (n + 1) →ₗ[ℚ] QMat n where
  toFun T := Matrix.of fun i j => T i.succ j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blkV (n : ℕ) : QMat (n + 1) →ₗ[ℚ] QVec n where
  toFun T i := T i.succ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blkM_aff {n : ℕ} (s : QMat n) (v : QVec n) : blkM n (affMat s v) = s := rfl
theorem blkV_aff {n : ℕ} (s : QMat n) (v : QVec n) : blkV n (affMat s v) = v := rfl
theorem aff_zero {n : ℕ} (s : QMat n) (v : QVec n) : affMat s v 0 0 = 1 := rfl

/-- The action of an affine matrix on `(y, w, c)`. -/
def ambAct (n : ℕ) : QMat (n + 1) →ₗ[ℚ] ((Amb n → ℚ) →ₗ[ℚ] (Amb n → ℚ)) :=
  LinearMap.mk₂ ℚ (fun T x => amb (blkM n T * ambM n x)
      ((blkM n T).mulVec (ambV n x) + ambC n x • blkV n T) (T 0 0 * ambC n x))
    (fun T T' x => by
      ext (ij | (_ | i)) <;> simp [amb, ambL, add_mul, Matrix.add_mulVec] <;> ring)
    (fun c T x => by
      ext (ij | (_ | i)) <;> simp [amb, Matrix.smul_mulVec] <;> ring)
    (fun T x x' => by
      ext (ij | (_ | i)) <;> simp [amb, mul_add, Matrix.mulVec_add] <;> ring)
    (fun c T x => by
      ext (ij | (_ | i)) <;> simp [amb, Matrix.mulVec_smul] <;> ring)

theorem ambAct_apply {n : ℕ} (s : QMat n) (v : QVec n) (y : QMat n) (w : QVec n) (c : ℚ) :
    ambAct n (affMat s v) (amb y w c) = amb (s * y) (s.mulVec w + c • v) c := by
  change amb _ _ (1 * c) = _
  rw [one_mul]; rfl

/-- The form `(y, w, c) ↦ form l a y w`. -/
def ambF {n : ℕ} (l : QMat n) (a : QVec n) : (Amb n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := AffModel.form l a (ambM n x) (ambV n x)
  map_add' x y := by
    simp only [AffModel.form, map_add, dotProduct_add, ← show ∀ z, mformL l z = mform l z from
      fun _ => rfl]; ring
  map_smul' c x := by
    simp only [AffModel.form, map_smul, dotProduct_smul, ← show ∀ z, mformL l z = mform l z from
      fun _ => rfl, smul_eq_mul, RingHom.id_apply]; ring

theorem ambF_amb {n : ℕ} (l : QMat n) (a : QVec n) (y : QMat n) (w : QVec n) (c : ℚ) :
    ambF l a (amb y w c) = AffModel.form l a y w := rfl

namespace AffModel

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

theorem S_mul (g h : gen Ω) : M.S (g * h) = M.S g * M.S h := by simp [S]
theorem S_one : M.S 1 = 1 := by simp [S]
theorem S_inv_mul (g : gen Ω) : M.S g⁻¹ * M.S g = 1 := by rw [← S_mul, inv_mul_cancel, S_one]
theorem S_mul_inv (g : gen Ω) : M.S g * M.S g⁻¹ = 1 := by rw [← S_mul, mul_inv_cancel, S_one]
theorem v_mul' (g h : gen Ω) : M.v (g * h) = M.v g + (M.S g).mulVec (M.v h) := M.v_mul g h
theorem v_one : M.v 1 = 0 := by
  have := M.v_mul' 1 1
  rw [mul_one, S_one, Matrix.one_mulVec] at this
  simpa using this
theorem v_inv (g : gen Ω) : M.v g⁻¹ = -(M.S g⁻¹).mulVec (M.v g) := by
  have := M.v_mul' g⁻¹ g
  rw [inv_mul_cancel, v_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem one_mem : (1 : QMat M.n) ∈ envF M.f := let ⟨_, _, h, _⟩ := M.gen_f; h
theorem S_mem (g : gen Ω) : M.S g ∈ envF M.f := M.σ_mem g

/-- The space `envF × V × ℚ`. -/
def W : Submodule ℚ (Amb M.n → ℚ) := (envF M.f).comap (ambM M.n)

theorem amb_mem {y : QMat M.n} {w : QVec M.n} {c : ℚ} : amb y w c ∈ M.W ↔ y ∈ envF M.f := Iff.rfl

def cW : Coord M.W := coord M.W

theorem tau_act (g : gen Ω) (y : QMat M.n) (w : QVec M.n) (c : ℚ) :
    ambAct M.n (glMat (M.τ g)) (amb y w c) = amb (M.S g * y) ((M.S g).mulVec w + c • M.v g) c := by
  rw [M.τ_eq, ambAct_apply]

theorem tau_mem (g : gen Ω) {x : Amb M.n → ℚ} (hx : x ∈ M.W) :
    ambAct M.n (glMat (M.τ g)) x ∈ M.W := by
  rw [← amb_eta x, tau_act]; exact mul_mem_envF (M.S_mem g) hx

/-- The representation on `W`. -/
def repW : gen Ω →* GL (Fin M.cW.n) ℚ :=
  MonoidHom.toHomUnits
    { toFun := fun g => LinearMap.toMatrix' (M.cW.op (ambAct M.n (glMat (M.τ g))))
      map_one' := by
        rw [← LinearMap.toMatrix'_one]; congr 1; refine LinearMap.ext fun x => ?_
        rw [Coord.op_apply, ← amb_eta (M.cW.emb x), tau_act, S_one, v_one]
        simp [amb_eta, M.cW.co_emb]
      map_mul' := fun g h => by
        rw [← LinearMap.toMatrix'_mul]; congr 1; refine LinearMap.ext fun x => ?_
        rw [mul_apply_eq_comp, Coord.op_apply, Coord.op_apply, Coord.op_apply,
          M.cW.emb_co _ (M.tau_mem h (M.cW.emb_mem x)), ← amb_eta (M.cW.emb x), tau_act, tau_act,
          tau_act, S_mul, v_mul', mul_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mulVec_smul, smul_add]
        rw [add_comm (ambC _ _ • M.v g), add_assoc] }

theorem act_repW (g : gen Ω) {x : Amb M.n → ℚ} (hx : x ∈ M.W) :
    act (M.repW g) (M.cW.co x) = M.cW.co (ambAct M.n (glMat (M.τ g)) x) := by
  change (LinearMap.toMatrix' _).mulVec _ = _
  rw [LinearMap.toMatrix'_mulVec, M.cW.op_co hx]

theorem tau_sint (g : gen Ω) {x : Amb M.n → ℚ} (hx : ∀ i, x i ∈ sint q₀) (i : Amb M.n) :
    ambAct M.n (glMat (M.τ g)) x i ∈ sint q₀ := by
  rw [← amb_eta x] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := amb_forall.1 hx
  have hs : ∀ i j, M.S g i j ∈ sint q₀ := fun i j => (M.σ_int g i j).1
  rw [tau_act]
  refine amb_forall.2 ⟨mat_mul_sint hs h1, fun i => ?_, h3⟩ i
  exact add_mem ((sint q₀).sum_mem fun k _ => mul_mem (hs i k) (h2 k)) (mul_mem h3 (M.v_int g i))

theorem repW_inGL (g : gen Ω) : InGL q₀ (M.repW g) := by
  have : ∀ g, ∀ i j, glMat (M.repW g) i j ∈ sint q₀ := fun g i j =>
    M.cW.co_sint M.valid.1 (M.tau_mem g (M.cW.emb_mem (Pi.single j 1)))
      (M.tau_sint g (M.cW.emb_sint fun k => by
        rw [Pi.single_apply]; split_ifs; exacts [(sint q₀).one_mem, (sint q₀).zero_mem])) i
  exact fun i j => ⟨this g i j, by rw [← map_inv]; exact this g⁻¹ i j⟩

theorem repW_conn : ConnPerfect M.repW.range :=
  M.τ_conn.of_aff (LinearMap.toMatrix'.toLinearMap ∘ₗ M.cW.op ∘ₗ ambAct M.n) 0
    fun g => (add_zero _).symm

/-- The base point. -/
def o : Amb M.n → ℚ := amb 1 0 1

theorem o_mem : M.o ∈ M.W := M.one_mem

theorem o_act (g : gen Ω) : ambAct M.n (glMat (M.τ g)) M.o = amb (M.S g) (M.v g) 1 := by
  rw [o, tau_act]; simp

theorem orbitW : SpanningOrbit q₀ M.repW (M.cW.co M.o) := by
  refine ⟨M.valid, M.repW_conn, M.repW_inGL, M.cW.co_sint M.valid.1 M.o_mem
    (amb_forall.2 ⟨one_sint, fun _ => (sint q₀).zero_mem, (sint q₀).one_mem⟩), ?_⟩
  simp only [M.act_repW _ M.o_mem, M.o_act]
  set Sp := (Submodule.span ℚ (Set.range fun g => M.cW.co (amb (M.S g) (M.v g) 1))).comap M.cW.co
  have hg : ∀ g, amb (M.S g) (M.v g) 1 ∈ Sp := fun g => Submodule.subset_span ⟨g, rfl⟩
  let ι : (QMat M.n × QVec M.n) →ₗ[ℚ] (Amb M.n → ℚ) :=
    ambL M.n ∘ₗ (LinearMap.fst ℚ _ _).prod ((LinearMap.snd ℚ _ _).prod 0)
  have hι : Submodule.span ℚ (Set.range fun g => (glMat (M.σ g) - 1, M.v g)) ≤ Sp.comap ι := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have := Sp.sub_mem (hg g) (hg 1)
    rw [amb_sub, S_one, v_one, sub_zero, sub_self] at this
    exact this
  rw [eq_top_iff]
  intro x _
  have hx := M.cW.emb_mem x
  rw [← M.cW.co_emb x]
  change M.cW.emb x ∈ Sp
  rw [← amb_eta (M.cW.emb x)]
  have h1 : amb (ambM _ (M.cW.emb x) - ambC _ (M.cW.emb x) • 1) (ambV _ (M.cW.emb x)) 0 ∈ Sp :=
    hι (M.dense _ (sub_mem hx (Submodule.smul_mem _ _ M.one_mem)) _)
  have h2 := Sp.add_mem h1 (Sp.smul_mem (ambC _ (M.cW.emb x)) (hg 1))
  convert h2 using 1
  rw [S_one, v_one]
  ext (ij | (_ | i)) <;> simp [amb]

/-- The integral form for `(l, a, b)`. -/
def formW (l : QMat M.n) (a : QVec M.n) (b : ℤ) : Fin M.cW.n → ℤ :=
  M.cW.form (ambF l a - (mform l 1 + b) • ambC M.n)

variable {M}

theorem PrimForm.int {m : ℕ} {l : QMat M.n} {a : QVec M.n} (h : M.PrimForm m l a) :
    ∀ x ∈ M.W, (∀ i, (x i).den = 1) → (ambF l a x).den = 1 := fun x hx hi =>
  h.1 _ hx (fun i j => hi (.inl (i, j))) _ fun i => hi (.inr (some i))

theorem PrimForm.one {m : ℕ} {l : QMat M.n} {a : QVec M.n} (h : M.PrimForm m l a) :
    (mform l 1).den = 1 := by
  simpa [form] using h.1 1 M.one_mem (fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl) 0
    fun _ => rfl

theorem PrimForm.int' {m : ℕ} {l : QMat M.n} {a : QVec M.n} (h : M.PrimForm m l a) (b : ℤ) :
    ∀ x ∈ M.W, (∀ i, (x i).den = 1) → ((ambF l a - (mform l 1 + b) • ambC M.n) x).den = 1 := by
  intro x hx hi
  obtain ⟨z, hz⟩ := (den_one_iff _).1 (h.int x hx hi)
  obtain ⟨z1, hz1⟩ := (den_one_iff _).1 h.one
  obtain ⟨z2, hz2⟩ := (den_one_iff _).1 (hi (.inr none))
  refine (den_one_iff _).2 ⟨z - (z1 + b) * z2, ?_⟩
  change _ = ambF l a x - (mform l 1 + b) * x (.inr none)
  push_cast; rw [hz, hz1, hz2]

theorem PrimForm.prim {m : ℕ} {l : QMat M.n} {a : QVec M.n} (h : M.PrimForm m l a) (b : ℤ) :
    Primitive m (M.formW l a b) := fun p hp hd => by
  obtain ⟨y, hy, hyi, w, hw, hpw⟩ := h.2 p hp hd
  refine M.cW.form_prim (h.int' b) ⟨amb y w 0, hy, (amb_forall (P := fun z => z.den = 1)).2 ⟨hyi, hw, rfl⟩, ?_⟩
  simpa [ambC_amb, ambF_amb] using hpw

theorem formAt_W {m : ℕ} {l : QMat M.n} {a : QVec M.n} (h : M.PrimForm m l a) (b : ℤ)
    (g : gen Ω) : formAt M.repW (M.cW.co M.o) (M.formW l a b) g = M.formG l a g - b := by
  rw [formAt, M.act_repW _ M.o_mem, formW, ← M.cW.form_spec (h.int' b) (M.tau_mem g M.o_mem),
    o_act]
  change form l a (M.S g) (M.v g) - (mform l 1 + b) * 1 = mformL l (M.S g - 1) + a ⬝ᵥ M.v g - b
  rw [map_sub]
  change _ = mform l (M.S g) - mform l 1 + _ - _
  unfold form; ring

end AffModel

theorem vecNonConc (H : NonConcC) : VecNonConcC := by
  intro q₀ d Ω M
  obtain ⟨C, c, hC, hc, H⟩ := H q₀ d _ Ω _ _ M.orbitW
  refine ⟨C, c, hC, hc, fun m hm l a b hl n hn => ?_⟩
  have := H m hm _ (hl.prim b) n hn
  simp only [← AffModel.formAt_W hl b]
  exact this

theorem vecSelection (H : SelectionC) : VecSelectionC := by
  intro q₀ d Ω M ϑ hϑ
  obtain ⟨c, hc, C, N, H⟩ := H q₀ d _ Ω _ _ M.orbitW ϑ hϑ
  refine ⟨c, hc, C, N, fun q hq hN I e l a b hI hprod n hn => ?_⟩
  refine le_trans (walk_mono fun g hg => hg.trans_le (le_of_eq ?_))
    (H q hq hN I e (fun p => M.formW (l p) (a p) (b p))
      (fun p hp => ⟨(hI p hp).1, (hI p hp).2.1, (hI p hp).2.2.prim _⟩) hprod n hn)
  refine sum_congr rfl fun p hp => ?_
  rw [AffModel.formAt_W (hI p hp).2.2]

end

end Shared
