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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Norm
public import TernaryKernel.Witness.Orders
public import TernaryKernel.Layers.SL3

/-!
# Generation of `SU₃` by plane subgroups through `e₀`

`emb a b A` places the block `A ∈ SU(⟨1, n⟩)` in the plane `⟨e₀, (0, a, b)⟩`, where
`n = b₁ N(a) + b₂ N(b)`. Over a field where `F[√-δ]` is a field, `H` together with the groups
of planes `⟨e₀, w⟩` for `w` in both norm classes generates `SU₃`. When `F[√-δ]` splits, the
three coordinate plane groups generate.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib
open scoped Matrix

noncomputable section

/-! ### The action on vectors -/

section Act

variable {R : Type} [CommRing R] {H : Subgroup (SL3 R)}

/-- The action on vectors. -/
def act (g : H) (x : Fin 3 → R) : Fin 3 → R := mat g *ᵥ x

theorem act_mul (g k : H) (x : Fin 3 → R) : act (g * k) x = act g (act k x) :=
  (Matrix.mulVec_mulVec _ _ _).symm

theorem act_one (x : Fin 3 → R) : act (1 : H) x = x := Matrix.one_mulVec x

theorem act_inv_act (g : H) (x : Fin 3 → R) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : H) (x : Fin 3 → R) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- `e₀`. -/
def e0 : Fin 3 → R := ![1, 0, 0]

theorem act_e0 (g : H) : act g e0 = ![mat g 0 0, mat g 1 0, mat g 2 0] := by
  ext i; fin_cases i <;> simp [act, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem fix_of_act {g : H} (h : act g e0 = e0) : Fix 0 (mat g) := by
  rw [act_e0] at h
  rw [fix_zero]
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem vec3 (x : Fin 3 → R) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

end Act

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ}

/-! ### Moves in a plane -/

/-- The form `⟨c₁, c₂⟩`. -/
def n2 (c₁ c₂ : F) (x : QA F δ × QA F δ) : F := c₁ * nq x.1 + c₂ * nq x.2

/-- The element of `SU(⟨c₁, c₂⟩)` sending `x` to `y`. -/
def mv2 (c₁ c₂ : F) (x y : QA F δ × QA F δ) : B2 (QA F δ) :=
  ⟨sc (n2 c₁ c₂ x)⁻¹ * (sc c₁ * (y.1 * cjQ x.1) + sc c₂ * (x.2 * cjQ y.2)),
   sc (n2 c₁ c₂ x)⁻¹ * (sc c₂ * (y.1 * cjQ x.2 - x.1 * cjQ y.2)),
   sc (n2 c₁ c₂ x)⁻¹ * (sc c₁ * (y.2 * cjQ x.1 - x.2 * cjQ y.1)),
   sc (n2 c₁ c₂ x)⁻¹ * (sc c₁ * (x.1 * cjQ y.1) + sc c₂ * (y.2 * cjQ x.2))⟩

theorem n2_eq (c₁ c₂ : F) (x : QA F δ × QA F δ) :
    (sc (n2 c₁ c₂ x) : QA F δ) = sc c₁ * (x.1 * cjQ x.1) + sc c₂ * (x.2 * cjQ x.2) := by
  rw [n2, sc_add, sc_mul, sc_mul, mul_cj, mul_cj]

theorem sc_inv_mul {c : F} (h : c ≠ 0) : (sc c⁻¹ : QA F δ) * sc c = 1 := by
  rw [← sc_mul, inv_mul_cancel₀ h, sc_one]

theorem mv2_app {c₁ c₂ : F} {x : QA F δ × QA F δ} (hx : n2 c₁ c₂ x ≠ 0) (y : QA F δ × QA F δ) :
    (mv2 c₁ c₂ x y).app x = y := by
  have h := sc_inv_mul (δ := δ) hx
  rw [n2_eq] at h
  simp only [mv2, B2.app, Prod.ext_iff]
  constructor
  · linear_combination y.1 * h
  · linear_combination y.2 * h

theorem good2_mv2 {c₁ c₂ : F} {x y : QA F δ × QA F δ} (hx : n2 c₁ c₂ x ≠ 0)
    (hy : n2 c₁ c₂ y = n2 c₁ c₂ x) : Good2 c₁ c₂ (mv2 c₁ c₂ x y) := by
  have h := sc_inv_mul (δ := δ) hx
  have e := congrArg (sc (δ := δ)) hy
  rw [n2_eq] at h
  rw [n2_eq, n2_eq] at e
  refine good2_of_shape ?_ ?_ ?_ ?_
  · simp only [mv2, B2.det]
    linear_combination (sc (n2 c₁ c₂ x)⁻¹ : QA F δ) ^ 2 *
      (sc c₁ * (x.1 * cjQ x.1) + sc c₂ * (x.2 * cjQ x.2)) * e +
      (sc (n2 c₁ c₂ x)⁻¹ * (sc c₁ * (x.1 * cjQ x.1) + sc c₂ * (x.2 * cjQ x.2)) + 1) * h
  · simp only [mv2, map_add, map_mul, cj_sc, cjQ_cjQ]; ring
  · simp only [mv2, map_sub, map_mul, cj_sc, cjQ_cjQ]; ring
  · simp only [mv2, map_sub, map_mul, cj_sc, cjQ_cjQ]; ring

/-- The block with second column `(x, y)`-image of `(1, 0)`. -/
def row2 (n : F) (p r : QA F δ) : B2 (QA F δ) := ⟨p, -(sc n * cjQ r), r, cjQ p⟩

theorem good2_row2 {n : F} {p r : QA F δ} (h : nq p + n * nq r = 1) : Good2 1 n (row2 n p r) := by
  have e := congrArg (sc (δ := δ)) h
  rw [sc_add, sc_mul, ← mul_cj, ← mul_cj, sc_one] at e
  refine good2_of_shape ?_ (by simp [row2]) (by simp [row2, sc_one]) (by simp [row2, sc_one])
  simp only [row2, B2.det]
  linear_combination e

/-! ### Planes through `e₀` -/

/-- The form on `P`. -/
def nP (b₁ b₂ : ℕ) (a b : QA F δ) : F := b₁ * nq a + b₂ * nq b

theorem nP_eq (a b : QA F δ) : (fm F δ b₁ b₂).n2 a b = sc (nP b₁ b₂ a b) := by
  rw [Form.n2, fm_nm, fm_nm, nP, sc_add, sc_mul, sc_mul, sc_nat, sc_nat]; rfl

theorem nv3 (z a b : QA F δ) : nv b₁ b₂ ![z, a, b] = nq z + nP b₁ b₂ a b := by
  simp [nv, nP]; ring

theorem nP_smul (t a b : QA F δ) : nP b₁ b₂ (t * a) (t * b) = nq t * nP b₁ b₂ a b := by
  simp [nP]; ring

/-- The block `A` acting on `⟨e₀, (0, a, b)⟩` and fixing its orthogonal; `m = 1/n`. -/
def embM (b₁ b₂ : ℕ) (m a b : QA F δ) (A : B2 (QA F δ)) : M3 (QA F δ) :=
  !![A.p, m * A.q * (b₁ * cjQ a), m * A.q * (b₂ * cjQ b);
     A.r * a, 1 + m * (A.s - 1) * (b₁ * (a * cjQ a)), m * (A.s - 1) * (b₂ * (a * cjQ b));
     A.r * b, m * (A.s - 1) * (b₁ * (b * cjQ a)), 1 + m * (A.s - 1) * (b₂ * (b * cjQ b))]

/-- `embM` with `m = 1/n`. -/
def emb (b₁ b₂ : ℕ) (a b : QA F δ) (A : B2 (QA F δ)) : M3 (QA F δ) :=
  embM b₁ b₂ (sc (nP b₁ b₂ a b)⁻¹) a b A

theorem embM_mul_frame {m a b : QA F δ} (hm : m * (fm F δ b₁ b₂).n2 a b = 1)
    (A : B2 (QA F δ)) :
    embM b₁ b₂ m a b A * (fm F δ b₁ b₂).frame a b =
      (fm F δ b₁ b₂).frame a b * top A.p A.q A.r A.s 1 := by
  simp only [Form.n2, Form.nm, fm_τ, fm_b₁, fm_b₂] at hm
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [embM, Form.frame, blk, top, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination A.q * hm
    | linear_combination (a * (A.s - 1) : QA F δ) * hm
    | linear_combination (b * (A.s - 1) : QA F δ) * hm

theorem inv_nP {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) :
    sc (nP b₁ b₂ a b)⁻¹ * (fm F δ b₁ b₂).n2 a b = 1 := by rw [nP_eq, sc_inv_mul h]

theorem emb_mul_frame {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (A : B2 (QA F δ)) :
    emb b₁ b₂ a b A * (fm F δ b₁ b₂).frame a b =
      (fm F δ b₁ b₂).frame a b * top A.p A.q A.r A.s 1 := embM_mul_frame (inv_nP h) A

theorem eq_of_frame {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) {X Y : M3 (QA F δ)}
    (e : X * (fm F δ b₁ b₂).frame a b = Y * (fm F δ b₁ b₂).frame a b) : X = Y :=
  eq_of_mul_eq (Form.isUnit_det_frame (inv_nP h)) e

theorem emb_mul {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (A B : B2 (QA F δ)) :
    emb b₁ b₂ a b (A.mul B) = emb b₁ b₂ a b A * emb b₁ b₂ a b B := by
  apply eq_of_frame h
  rw [emb_mul_frame h, mul_assoc, emb_mul_frame h, ← mul_assoc, emb_mul_frame h, mul_assoc,
    top_mul_top, mul_one]; rfl

theorem emb_one {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) : emb b₁ b₂ a b B2.one = 1 := by
  apply eq_of_frame h
  rw [emb_mul_frame h, B2.one, top_one, mul_one, one_mul]

theorem inSU_emb {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) {A : B2 (QA F δ)}
    (hA : Good2 1 (nP b₁ b₂ a b) A) : (fm F δ b₁ b₂).InSU (emb b₁ b₂ a b A) := by
  obtain ⟨hd, h1, h2, h3⟩ := hA
  have e1 := congrArg (sc (δ := δ)) h1
  have e2 := congrArg (sc (δ := δ)) h2
  have e4 := congrArg cjQ h3
  rw [sc_add, sc_mul, sc_mul, ← mul_cj, ← mul_cj] at e1 e2
  simp only [sc_one] at e1 e2 h3 e4
  simp only [map_add, map_mul, cj_sc, cjQ_cjQ, map_zero, map_one] at e4
  refine Form.inSU_of_top (inv_nP h) (emb_mul_frame h A) ?_ ?_ ?_ ?_ ?_ (by simp)
  · rw [mul_one]; exact hd
  all_goals simp only [nP_eq, fm_τ]
  · linear_combination e1
  · linear_combination h3
  · linear_combination e4
  · linear_combination e2

theorem emb_mulVec {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (A : B2 (QA F δ)) (z t : QA F δ) :
    emb b₁ b₂ a b A *ᵥ ![z, t * a, t * b] =
      ![(A.app (z, t)).1, (A.app (z, t)).2 * a, (A.app (z, t)).2 * b] := by
  have hm := inv_nP h
  simp only [Form.n2, Form.nm, fm_τ, fm_b₁, fm_b₂] at hm
  refine funext fun i => ?_
  fin_cases i <;> simp [emb, embM, B2.app, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination (A.q * t) * hm
  · linear_combination (a * (A.s - 1) * t : QA F δ) * hm
  · linear_combination (b * (A.s - 1) * t : QA F δ) * hm

/-- The coordinate of `(a', b')` along `(a, b)`. -/
def coP (b₁ b₂ : ℕ) (a b a' b' : QA F δ) : QA F δ :=
  sc (nP b₁ b₂ a b)⁻¹ * ((b₁ : QA F δ) * (a' * cjQ a) + (b₂ : QA F δ) * (b' * cjQ b))

theorem emb_mulVec_zero (a b : QA F δ) (A : B2 (QA F δ)) (z a' b' : QA F δ) :
    (emb b₁ b₂ a b A *ᵥ ![z, a', b']) 0 = A.p * z + A.q * coP b₁ b₂ a b a' b' := by
  simp [emb, embM, coP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- The element of `SU₃` acting by `A` on `⟨e₀, (0, a, b)⟩`. -/
def embG {a b : QA F δ} (h : nP b₁ b₂ a b ≠ 0) (A : B2 (QA F δ))
    (hA : Good2 1 (nP b₁ b₂ a b) A) : SUq F δ b₁ b₂ := ofSU _ (inSU_emb h hA)

/-- `S` contains `SU(⟨e₀, (0, a, b)⟩)`. -/
def HasE (S : Subgroup (SUq F δ b₁ b₂)) (a b : QA F δ) : Prop :=
  nP b₁ b₂ a b ≠ 0 ∧ ∀ g : SUq F δ b₁ b₂, (∃ A, Good2 1 (nP b₁ b₂ a b) A ∧
    mat g = emb b₁ b₂ a b A) → g ∈ S

/-- `S` contains the three coordinate plane groups. -/
def HasPl (S : Subgroup (SUq F δ b₁ b₂)) : Prop := ∀ k g, Fix k (mat g) → g ∈ S

/-! ### The inert case -/

variable {S : Subgroup (SUq F δ b₁ b₂)}

theorem nv_e0 (g : SUq F δ b₁ b₂) : nq (act g e0 0) + nP b₁ b₂ (act g e0 1) (act g e0 2) = 1 := by
  have := nv_mulVec g e0
  rw [← nv3, ← vec3]
  exact this.trans (by simp [nv, e0])

/-- Reach `e₀` from a point whose component in `P` is not isotropic. -/
theorem reach_of_ne (hH : ∀ g, Fix 0 (mat g) → g ∈ S)
    (hE : ∀ c : F, c ≠ 0 → ∃ a b, HasE S a b ∧ Nm F δ (c * nP b₁ b₂ a b))
    {z a' b' : QA F δ} (hn : nq z + nP b₁ b₂ a' b' = 1) (h0 : nP b₁ b₂ a' b' ≠ 0) :
    ∃ g ∈ S, act g ![z, a', b'] = e0 := by
  obtain ⟨a, b, ⟨h, hS⟩, hc⟩ := hE _ h0
  obtain ⟨t, ht⟩ := (hc.mul ((nm_sq (δ := δ) (nP b₁ b₂ a b)⁻¹))).ex
  have ht' : nq t * nP b₁ b₂ a b = nP b₁ b₂ a' b' := by rw [ht]; field_simp
  have hmv : Good2 (b₁ : F) b₂ (mv2 b₁ b₂ (a', b') (t * a, t * b)) :=
    good2_mv2 h0 ((nP_smul t a b).trans ht')
  have e1 : (put 0 (mv2 (b₁ : F) b₂ (a', b') (t * a, t * b))) *ᵥ ![z, a', b'] = ![z, t * a, t * b] := by
    rw [put_mulVec]; exact congrArg (unpr 0 z) (mv2_app (c₁ := (b₁ : F)) (c₂ := b₂) (x := (a', b')) h0 _)
  have hx : n2 1 (nP b₁ b₂ a b) (z, t) = 1 := by simp only [n2]; linear_combination hn + ht'
  have hx0 : n2 1 (nP b₁ b₂ a b) (z, t) ≠ 0 := by rw [hx]; exact one_ne_zero
  have hA := good2_mv2 (y := (1, 0)) hx0 (by rw [hx]; simp [n2])
  refine ⟨embG h _ hA * ofSU _ (inSU_put (b₁ := b₁) (b₂ := b₂) 0 hmv),
    mul_mem (hS _ ⟨_, hA, rfl⟩) (hH _ (fix_put 0 _)), ?_⟩
  rw [act_mul]
  change emb b₁ b₂ a b _ *ᵥ (put 0 _ *ᵥ _) = _
  rw [e1, emb_mulVec h, mv2_app hx0]
  simp [e0]

/-- A block moving `(z, α)` off the circle `N(z) = 1`. -/
theorem exists_off {n : F} {μ z : QA F δ} (hμ : nq μ = n) (hn : n ≠ 0) (hz : nq z = 1)
    (α : QA F δ) : ∃ A, Good2 1 n A ∧ nq (A.p * z + A.q * α) ≠ 1 := by
  by_cases hα : n * nq α = 1
  · refine ⟨row2 n (sc (3 / 5)) (sc (4 / 5) * cjQ (z * cjQ α)), good2_row2 ?_, ?_⟩
    · simp only [nq_mul, nq_sc, nq_cj, hz]; linear_combination (16 / 25 : F) * hα
    · have e : (row2 n (sc (3 / 5)) (sc (4 / 5) * cjQ (z * cjQ α))).p * z +
          (row2 n (sc (3 / 5)) (sc (4 / 5) * cjQ (z * cjQ α))).q * α = sc (1 / 5) * -z := by
        have e := congrArg (sc (δ := δ)) hα
        rw [sc_mul, ← mul_cj, sc_one] at e
        have e5 : (sc (1 / 5) : QA F δ) = sc (4 / 5) - sc (3 / 5) := by rw [← sc_sub]; norm_num
        simp only [row2, map_mul, cj_sc, cjQ_cjQ, e5]
        linear_combination (-(sc (4 / 5) * z) : QA F δ) * e
      rw [e, nq_mul, nq_sc, nq_neg, hz]; norm_num
  · have hr : n * nq (iq μ) = 1 := by
      have := congrArg nq (mul_iq (x := μ) (hμ ▸ hn))
      rwa [nq_mul, hμ, nq_one] at this
    refine ⟨row2 n 0 (iq μ), good2_row2 (by rw [nq_zero, zero_add, hr]), ?_⟩
    simp only [row2, zero_mul, zero_add, nq_mul, nq_neg, nq_sc, nq_cj]
    intro e
    apply hα
    linear_combination e - n * nq α * hr

/-- **Generation at inert places.** -/
theorem eq_top_of_hasE (hH : ∀ g, Fix 0 (mat g) → g ∈ S)
    (hE : ∀ c : F, c ≠ 0 → ∃ a b, HasE S a b ∧ Nm F δ (c * nP b₁ b₂ a b)) : S = ⊤ := by
  have main : ∀ g : SUq F δ b₁ b₂, nP b₁ b₂ (act g e0 1) (act g e0 2) ≠ 0 → g ∈ S := by
    intro g h0
    obtain ⟨k, hk, e⟩ := reach_of_ne hH hE (nv_e0 g) h0
    rw [← vec3, ← act_mul] at e
    have := hH _ (fix_of_act e)
    simpa using mul_mem (inv_mem hk) this
  refine eq_top_iff.2 fun g _ => ?_
  by_cases h0 : nP b₁ b₂ (act g e0 1) (act g e0 2) = 0
  · obtain ⟨a, b, ⟨h, hS⟩, hc⟩ := hE 1 one_ne_zero
    rw [one_mul] at hc
    obtain ⟨μ, hμ⟩ := hc.ex
    have hz : nq (act g e0 0) = 1 := by have := nv_e0 g; rwa [h0, add_zero] at this
    obtain ⟨A, hA, hoff⟩ := exists_off hμ h hz (coP b₁ b₂ a b (act g e0 1) (act g e0 2))
    have hk : embG h A hA * g ∈ S := main _ fun e => hoff (by
      have := nv_e0 (embG h A hA * g)
      rw [e, add_zero, act_mul, vec3 (act g e0)] at this
      rw [← emb_mulVec_zero]; exact this)
    simpa using mul_mem (inv_mem (hS (embG h A hA) ⟨_, hA, rfl⟩)) hk
  · exact main g h0

/-! ### The split case -/

theorem fix_joinM {r : F} (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (h1 : (b₁ : F) ≠ 0)
    (h2 : (b₂ : F) ≠ 0) (k : Fin 3) {A : M3 F}
    (hc : ∀ i, A i k = (1 : M3 F) i k)
    (hw : ∀ j, A.adjugate k j = (1 : M3 F) k j) : Fix k (joinM (δ := δ) b₁ b₂ r A) := by
  intro i
  have hone : evH r hr ((1 : M3 (QA F δ)) i k) = (1 : M3 F) i k ∧
      evH (-r) (sq_neg' hr) ((1 : M3 (QA F δ)) i k) = (1 : M3 F) i k := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  refine ext_evH hr h0 ?_ ?_
  · rw [hone.1, ← hc i]; exact evH_mkQ hr h0 _ _
  · rw [hone.2]
    refine (evH_mkQ' hr h0 _ _).trans ?_
    rw [dualM, gram, gramInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, hw]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.one_apply_eq, mul_one]
      fin_cases i <;> simp [h1, h2]
    · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]; simp

/-- **Generation at split places.** -/
theorem eq_top_of_split {r : F} (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (h1 : (b₁ : F) ≠ 0)
    (h2 : (b₂ : F) ≠ 0) (hS : HasPl S) : S = ⊤ := by
  let E := splitEquiv hr h0 h1 h2
  have : S.comap E.symm.toMonoidHom = ⊤ := by
    refine LayerLib.eq_top_of_tv_mem fun i j hij c => ?_
    obtain ⟨hi, hj⟩ := LayerLib.third_ne i j hij
    refine hS (LayerLib.third i j) _ (fix_joinM hr h0 h1 h2 _ (A := (LayerLib.tv hij c).1)
      (fun u => ?_) fun w => ?_)
    · refine (LayerLib.tv_apply hij c u _).trans ?_
      rw [Matrix.one_apply]; simp [hj.symm]
    · change LayerLib.mat (LayerLib.tv hij c)⁻¹ _ w = _
      rw [LayerLib.tv_inv]
      refine (LayerLib.tv_apply hij (-c) _ w).trans ?_
      rw [Matrix.one_apply]; simp [hi]
  refine eq_top_iff.2 fun g _ => ?_
  have : E g ∈ S.comap E.symm.toMonoidHom := this ▸ Subgroup.mem_top _
  simpa using this

end

end PlaneLib
