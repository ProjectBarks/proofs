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

public import FunctionFieldKernel.TameCover.Cover

/-!
# Lifting conjugation by `GL₂(F)` to a tame cover

Conjugation by an invertible matrix `M` lifts uniquely to the cover. For `g` fixed by this
conjugation, `C.tp M g` is the difference between the lifted conjugate of a lift of `g` and
the lift itself.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace TameCover

open LocalGroup
open Matrix (det_mul det_one det_smul det_fin_two det_fin_two_of mul_nonsing_inv nonsing_inv_mul
  nonsing_inv_mul_cancel_right mul_nonsing_inv_cancel_right)

variable {F A E : Type} [Field F] [LField F] [Group A] [Group E] {n : ℕ}

/-! ### Conjugation by invertible matrices -/

theorem det_conj {M : M2 F} (hM : M.det ≠ 0) (g : G F) : (M * mat g * M⁻¹).det = 1 := by
  rw [det_mul, det_mul, g.2, mul_one, ← det_mul, mul_nonsing_inv _ hM.isUnit, det_one]

open Classical in
/-- Conjugation by the matrix `M` (the identity if `M` is singular). -/
def cj (M : M2 F) : G F →* G F :=
  if hM : M.det ≠ 0 then
    { toFun := fun g => ⟨M * mat g * M⁻¹, det_conj hM g⟩
      map_one' := Subtype.ext (by
        change M * 1 * M⁻¹ = 1
        rw [mul_one, mul_nonsing_inv _ hM.isUnit])
      map_mul' := fun g h => Subtype.ext (by
        change M * (mat g * mat h) * M⁻¹ = M * mat g * M⁻¹ * (M * mat h * M⁻¹)
        rw [show M * mat g * M⁻¹ * (M * mat h * M⁻¹) = M * mat g * (M⁻¹ * M) * mat h * M⁻¹ by
          simp only [mul_assoc], nonsing_inv_mul _ hM.isUnit, mul_one]; simp only [mul_assoc]) }
  else MonoidHom.id _

theorem mat_cj {M : M2 F} (hM : M.det ≠ 0) (g : G F) : mat (cj M g) = M * mat g * M⁻¹ := by
  rw [cj, dite_eq_left hM]; rfl

theorem cj_eq_iff {M : M2 F} (hM : M.det ≠ 0) {g h : G F} :
    cj M g = h ↔ mat h * M = M * mat g := by
  constructor
  · rintro rfl; rw [mat_cj hM, nonsing_inv_mul_cancel_right _ _ hM.isUnit]
  · intro e; apply Subtype.ext
    change mat _ = mat h
    rw [mat_cj hM, ← e, mul_nonsing_inv_cancel_right _ _ hM.isUnit]

theorem det_mat (g : G F) : (mat g).det ≠ 0 := by rw [g.2]; exact one_ne_zero

theorem cj_mat (k g : G F) : cj (mat k) g = k * g * k⁻¹ :=
  (cj_eq_iff (det_mat k)).2 (by rw [← mat_mul, ← mat_mul, inv_mul_cancel_right])

theorem cj_mul {M N : M2 F} (hM : M.det ≠ 0) (hN : N.det ≠ 0) (g : G F) :
    cj (M * N) g = cj M (cj N g) := by
  apply Subtype.ext
  change mat _ = mat _
  rw [mat_cj (by rw [det_mul]; exact mul_ne_zero hM hN), mat_cj hM, mat_cj hN, Matrix.mul_inv_rev]
  simp only [mul_assoc]

theorem cj_smul {M : M2 F} (hM : M.det ≠ 0) {r : F} (hr : r ≠ 0) : cj (r • M) = cj M := by
  ext1 g
  rw [cj_eq_iff (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hr) hM), Matrix.mul_smul,
    Matrix.smul_mul, (cj_eq_iff hM).1 rfl]

/-- The matrix `diag(r, 1)`. -/
def dm (r : Fˣ) : M2 F := !![(r : F), 0; 0, 1]

@[simp] theorem det_dm (r : Fˣ) : (dm r).det = r := by simp [dm, det_fin_two_of]

theorem cj_dm (r : Fˣ) (g : G F) :
    cj (dm r) g = mk2 (g 0 0) (r * g 0 1) (g 1 0 / r) (g 1 1) (by
      have := r.ne_zero; field_simp; linear_combination det_eq g) := by
  rw [cj_eq_iff (by simp)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dm, Matrix.mul_apply, Fin.sum_univ_two, mk2];
    field_simp

theorem cj_dm_un (r : Fˣ) (t : F) : cj (dm r) (un t) = un (r * t) := by
  rw [cj_dm]; apply ext2 <;> simp

theorem cj_dm_lo (r : Fˣ) (t : F) : cj (dm r) (lo t) = lo (t / r) := by
  rw [cj_dm]; apply ext2 <;> simp

theorem cj_dm_dg (r t : Fˣ) : cj (dm r) (dg t) = dg t := by
  rw [cj_dm]; apply ext2 <;> simp

theorem exists_eq_mul_dm {M : M2 F} (hM : M.det ≠ 0) :
    ∃ k : G F, M = mat k * dm (Units.mk0 _ hM) := by
  refine ⟨mk2 (M 0 0 / M.det) (M 0 1) (M 1 0 / M.det) (M 1 1) ?_, ?_⟩
  · rw [div_mul_eq_mul_div, mul_div_assoc', ← sub_div, ← det_fin_two, div_self hM]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dm, Matrix.mul_apply, Fin.sum_univ_two, mk2, hM]

namespace Cov

variable (C : Cov F A E n)

/-! ### Lifts -/

/-- `R` is the graph of a lift of `τ` to the cover. -/
structure IsLift (C : Cov F A E n) (τ : G F →* G F) (R : Subgroup (E × E)) : Prop where
  lies : ∀ e f, (e, f) ∈ R → ∃ g, C.Over e g ∧ C.Over f (τ g)
  ex : ∀ g, ∃ e f, (e, f) ∈ R ∧ C.Over e g
  ker : ∀ z f, (C.ι z, f) ∈ R → f = C.ι z
  ι_mem : ∀ z, (C.ι z, C.ι z) ∈ R

variable {C} {τ τ' : G F →* G F} {R R' : Subgroup (E × E)}

theorem IsLift.over' (h : C.IsLift τ R) {e f : E} {g : G F} (hR : (e, f) ∈ R)
    (he : C.Over e g) : C.Over f (τ g) := by
  obtain ⟨g', h1, h2⟩ := h.lies e f hR
  rwa [he.unique h1]

theorem IsLift.ex' (h : C.IsLift τ R) {e : E} {g : G F} (he : C.Over e g) :
    ∃ f, (e, f) ∈ R := by
  obtain ⟨e', f, hR, he'⟩ := h.ex g
  obtain ⟨a, rfl⟩ := he.exists he'
  exact ⟨_, mul_mem (h.ι_mem a) hR⟩

theorem IsLift.uniq (h : C.IsLift τ R) {e f f' : E} (h1 : (e, f) ∈ R) (h2 : (e, f') ∈ R) :
    f = f' := by
  have : (C.ι 0, f * f'⁻¹) ∈ R := by simpa using mul_mem h1 (inv_mem h2)
  simpa [mul_inv_eq_one] using h.ker 0 _ this

variable (C) in
/-- The elements of `SL₂(F)` over which some pair of `R` lies. -/
def img (R : Subgroup (E × E)) : Subgroup (G F) :=
  ((R.map (MonoidHom.fst _ _)).map C.θ).comap C.j

theorem mem_img {g : G F} : g ∈ C.img R ↔ ∃ e f, (e, f) ∈ R ∧ C.Over e g :=
  ⟨fun ⟨e, ⟨⟨_, f⟩, h, rfl⟩, he⟩ => ⟨e, f, h, he⟩, fun ⟨e, f, h, he⟩ => ⟨e, ⟨(e, f), h, rfl⟩, he⟩⟩

/-- Two lifts of the same endomorphism agree. -/
theorem IsLift.le (h : C.IsLift τ R) (h' : C.IsLift τ R') : R ≤ R' := by
  have key : ∀ g, ∃ z, ∀ e f f', C.Over e g → (e, f) ∈ R → (e, f') ∈ R' → f = C.ι z * f' :=
    fun g => by
      obtain ⟨e₀, f₀, h₀, he₀⟩ := h.ex g
      obtain ⟨f₁, h₁⟩ := h'.ex' he₀
      obtain ⟨z, hz⟩ := (h.over' h₀ he₀).exists (h'.over' h₁ he₀)
      refine ⟨z, fun e f f' he hf hf' => ?_⟩
      obtain ⟨a, rfl⟩ := he.exists he₀
      rw [h.uniq hf (mul_mem (h.ι_mem a) h₀), h'.uniq hf' (mul_mem (h'.ι_mem a) h₁), hz,
        C.ι_ι, C.ι_ι, add_comm]
  choose d hd using key
  have hmul : ∀ g g', d (g * g') = d g + d g' := fun g g' => by
    obtain ⟨e, f, hf, he⟩ := h.ex g
    obtain ⟨e₂, f₂, hf₂, he₂⟩ := h.ex g'
    obtain ⟨f', hf'⟩ := h'.ex' he
    obtain ⟨f₂', hf₂'⟩ := h'.ex' he₂
    have := hd _ _ _ _ (he.mul he₂) (mul_mem hf hf₂) (mul_mem hf' hf₂')
    change f * f₂ = C.ι _ * (f' * f₂') at this
    rw [hd _ _ _ _ he hf hf', hd _ _ _ _ he₂ hf₂ hf₂', mul_assoc, C.mul_ι', C.ι_ι] at this
    exact C.ι_inj (mul_right_cancel this).symm
  let D : G F →* Multiplicative (ZMod n) := MonoidHom.mk' (fun g => Multiplicative.ofAdd (d g)) hmul
  rintro ⟨e, f⟩ hf
  obtain ⟨g, he, -⟩ := h.lies e f hf
  obtain ⟨f', hf'⟩ := h'.ex' he
  have : d g = 0 := hom_eq_one D g
  rwa [hd g e f f' he hf hf', this, ι_zero, one_mul]

theorem isLift_of {T : Frame F E n} (hι : T.ι = C.ι) (hc : ∀ s t, T.c s t = C.c s t)
    (hX : ∀ u, C.Over (T.X u) (τ (un u))) (hY : ∀ u, C.Over (T.Y u) (τ (lo u))) :
    C.IsLift τ (C.fr.rel (T := T) (φ := AddMonoidHom.id _) hc) where
  lies e f h := by
    let Q : Subgroup (E × E) :=
      { carrier := {p | ∃ g, C.Over p.1 g ∧ C.Over p.2 (τ g)}
        mul_mem' := fun ⟨g, h1, h2⟩ ⟨g', h3, h4⟩ => ⟨g * g', h1.mul h3, by
          rw [map_mul]; exact h2.mul h4⟩
        one_mem' := ⟨1, C.over_one, by rw [map_one]; exact C.over_one⟩
        inv_mem' := fun ⟨g, h1, h2⟩ => ⟨g⁻¹, h1.inv, by rw [map_inv]; exact h2.inv⟩ }
    have : C.fr.rel (T := T) (φ := AddMonoidHom.id _) hc ≤ Q := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨z, rfl⟩)
      · exact ⟨_, over_can par_un u, hX u⟩
      · exact ⟨_, over_can par_lo u, hY u⟩
      · exact ⟨1, C.over_ι z, by rw [map_one]; change C.Over (T.ι z) 1; rw [hι]; exact C.over_ι z⟩
    exact this h
  ex g := mem_img.1 (by
    rw [eq_top_of_un_lo (H := C.img _)
      (fun u => mem_img.2 ⟨_, _, C.fr.rel_X _ u, over_can par_un u⟩)
      (fun u => mem_img.2 ⟨_, _, C.fr.rel_Y _ u, over_can par_lo u⟩)]
    trivial)
  ker z f h := by rw [C.rel_graph (hc := hc) h, hι]; rfl
  ι_mem z := by
    have := C.fr.rel_ι (T := T) (φ := AddMonoidHom.id _) hc z
    rwa [hι] at this

variable (C) in
theorem isLift_dm (r : Fˣ) : C.IsLift (cj (dm r))
    (C.fr.rel (T := C.fr.twist r) (φ := AddMonoidHom.id _) (C.fr.twist_c C.T C.odd)) :=
  isLift_of (T := C.fr.twist r) rfl (C.fr.twist_c C.T C.odd) (fun u => by rw [cj_dm_un]; exact over_can par_un _)
    (fun u => by rw [cj_dm_lo]; exact over_can par_lo _)

variable (C) in
/-- The graph of conjugation by `e₀` over `SL₂(F)`. -/
def inn (e₀ : E) : Subgroup (E × E) :=
  ((C.j.range.comap C.θ).map ((MonoidHom.id E).prod (MulAut.conj e₀).toMonoidHom))

theorem mem_inn {e₀ e f : E} : (e, f) ∈ C.inn e₀ ↔ (∃ g, C.Over e g) ∧ f = e₀ * e * e₀⁻¹ :=
  ⟨fun ⟨_, ⟨g, hg⟩, h⟩ => by cases h; exact ⟨⟨g, hg.symm⟩, rfl⟩,
    fun ⟨⟨g, hg⟩, h⟩ => ⟨e, ⟨g, hg.symm⟩, Prod.ext rfl h.symm⟩⟩

theorem inn_mk {e₀ e : E} {g : G F} (h : C.Over e g) : (e, e₀ * e * e₀⁻¹) ∈ C.inn e₀ :=
  mem_inn.2 ⟨⟨g, h⟩, rfl⟩

theorem isLift_inn {e₀ : E} {k : G F} (h₀ : C.Over e₀ k) : C.IsLift (cj (mat k)) (C.inn e₀) where
  lies e f h' := by
    obtain ⟨⟨g, h⟩, rfl⟩ := mem_inn.1 h'
    exact ⟨g, h, by rw [cj_mat]; exact (h₀.mul h).mul h₀.inv⟩
  ex g := ⟨_, _, inn_mk (C.over_lf g), C.over_lf g⟩
  ker z f h := by rw [(mem_inn.1 h).2, C.cen, mul_inv_cancel_right]
  ι_mem z := mem_inn.2 ⟨⟨1, C.over_ι z⟩, by rw [C.cen, mul_inv_cancel_right]⟩

/-- Composition of relations. -/
def comp (R' R : Subgroup (E × E)) : Subgroup (E × E) where
  carrier := {p | ∃ m, (p.1, m) ∈ R ∧ (m, p.2) ∈ R'}
  mul_mem' := fun ⟨m, h1, h2⟩ ⟨m', h3, h4⟩ => ⟨m * m', mul_mem h1 h3, mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem R, one_mem R'⟩
  inv_mem' := fun ⟨m, h1, h2⟩ => ⟨m⁻¹, inv_mem h1, inv_mem h2⟩

theorem IsLift.comp (h' : C.IsLift τ' R') (h : C.IsLift τ R) :
    C.IsLift (τ'.comp τ) (comp R' R) where
  lies := by
    rintro e f ⟨m, h1, h2⟩
    obtain ⟨g, hg, hm⟩ := h.lies e m h1
    exact ⟨g, hg, h'.over' h2 hm⟩
  ex g := by
    obtain ⟨e, m, h1, hg⟩ := h.ex g
    obtain ⟨f, h2⟩ := h'.ex' (h.over' h1 hg)
    exact ⟨e, f, ⟨m, h1, h2⟩, hg⟩
  ker := by
    rintro z f ⟨m, h1, h2⟩
    obtain rfl := h.ker z m h1
    exact h'.ker z f h2
  ι_mem z := ⟨_, h.ι_mem z, h'.ι_mem z⟩

variable (C) in
theorem exists_lift (M : M2 F) : ∃ R, C.IsLift (cj M) R := by
  by_cases hM : M.det = 0
  · have e : cj M = cj (mat (1 : G F)) := by ext1 g; rw [cj_mat]; simp [cj, hM]
    exact ⟨_, e ▸ isLift_inn C.over_one⟩
  · obtain ⟨k, hk⟩ := exists_eq_mul_dm hM
    have e : cj M = (cj (mat k)).comp (cj (dm (Units.mk0 _ hM))) := by
      ext1 g
      conv_lhs => rw [hk]
      exact cj_mul (det_mat k) (by rw [det_dm]; exact hM) g
    exact ⟨_, e ▸ (isLift_inn (C.over_lf k)).comp (C.isLift_dm (Units.mk0 _ hM))⟩

/-! ### The pairing -/

variable (C)

open Classical in
/-- The lift of an endomorphism, when one exists. -/
def lft (τ : G F →* G F) : Subgroup (E × E) :=
  if h : ∃ R, C.IsLift τ R then h.choose else ⊥

theorem isLift (M : M2 F) : C.IsLift (cj M) (C.lft (cj M)) := by
  rw [lft, dite_eq_left (C.exists_lift M)]; exact (C.exists_lift M).choose_spec

theorem mem_lft {M : M2 F} (h : C.IsLift (cj M) R) {p : E × E} : p ∈ C.lft (cj M) ↔ p ∈ R :=
  ⟨fun hp => (C.isLift M).le h hp, fun hp => h.le (C.isLift M) hp⟩

open Classical in
/-- The image of the chosen lift of `g` under the lift of `τ`. -/
def act (τ : G F →* G F) (g : G F) : E :=
  if h : ∃ f, (C.lf g, f) ∈ C.lft τ then h.choose else 1

theorem act_mem (M : M2 F) (g : G F) : (C.lf g, C.act (cj M) g) ∈ C.lft (cj M) := by
  rw [act, dite_eq_left ((C.isLift M).ex' (C.over_lf g))]
  exact ((C.isLift M).ex' (C.over_lf g)).choose_spec

/-- The pairing between conjugation by `M` and a fixed element `g`. -/
def tp (M : M2 F) (g : G F) : ZMod n := C.df (C.act (cj M) g) (C.lf g)

variable {C}

theorem tp_eq {M : M2 F} {g : G F} {e f : E} (he : C.Over e g) (h : (e, f) ∈ C.lft (cj M)) :
    f = C.ι (C.tp M g) * e ∨ cj M g ≠ g := by
  by_cases hg : cj M g = g
  · left
    have h1 := (C.isLift M).over' (C.act_mem M g) (C.over_lf g)
    rw [hg] at h1
    obtain ⟨a, rfl⟩ := he.exists (C.over_lf g)
    rw [(C.isLift M).uniq h (mul_mem ((C.isLift M).ι_mem a) (C.act_mem M g)), tp]
    conv_lhs => rw [df_spec h1 (C.over_lf g)]
    rw [C.ι_ι, C.ι_ι, add_comm]
  · exact Or.inr hg

theorem eq_tp {M : M2 F} {g : G F} {e : E} {z : ZMod n} (hg : cj M g = g) (he : C.Over e g)
    (h : (e, C.ι z * e) ∈ C.lft (cj M)) : C.tp M g = z :=
  C.ι_inj (mul_right_cancel ((tp_eq he h).resolve_right (not_not.2 hg))).symm

theorem eq_tp' {M : M2 F} (hR : C.IsLift (cj M) R) {g : G F} {e : E} {z : ZMod n}
    (hg : cj M g = g) (he : C.Over e g) (h : (e, C.ι z * e) ∈ R) : C.tp M g = z :=
  eq_tp hg he ((C.mem_lft hR).2 h)

variable (C)

/-- On the diagonal torus the pairing is the Steinberg cocycle. -/
theorem tp_dm (r t : Fˣ) : C.tp (dm r) (dg t) = C.c r t := by
  rw [C.T.skew C.odd t r]
  refine eq_tp' (C.isLift_dm r) (cj_dm_dg r t) (C.over_fr_H t) ?_
  have := C.fr.rel_H (T := C.fr.twist r) (φ := AddMonoidHom.id _) (C.fr.twist_c C.T C.odd) t
  rwa [Frame.twist_H] at this

theorem tp_congr {M N : M2 F} (h : cj M = cj N) (g : G F) : C.tp M g = C.tp N g := by
  rw [tp, tp, h]

theorem tp_smul {M : M2 F} (hM : M.det ≠ 0) {r : F} (hr : r ≠ 0) (g : G F) :
    C.tp (r • M) g = C.tp M g := C.tp_congr (cj_smul hM hr) g

/-- Invariance under simultaneous conjugation. -/
theorem tp_conj {M : M2 F} (hM : M.det ≠ 0) (k : G F) {g : G F} (hg : cj M g = g) :
    C.tp (mat k * M * mat k⁻¹) (k * g * k⁻¹) = C.tp M g := by
  have hkM : (mat k * M).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (det_mat k) hM
  have hR := ((isLift_inn (C.over_lf k)).comp (C.isLift M)).comp (isLift_inn (C.over_lf k).inv)
  have e : cj (mat k * M * mat k⁻¹) = ((cj (mat k)).comp (cj M)).comp (cj (mat k⁻¹)) := by
    ext1 x; rw [cj_mul hkM (det_mat _), cj_mul (det_mat k) hM]; rfl
  rw [← e] at hR
  have h1 := C.act_mem M g
  rw [(tp_eq (C.over_lf g) h1).resolve_right (not_not.2 hg)] at h1
  have h0 := ((C.over_lf k).mul (C.over_lf g)).mul (C.over_lf k).inv
  refine eq_tp' hR ?_ h0 ⟨C.lf g, mem_inn.2 ⟨⟨_, h0⟩, by group⟩, _, h1,
    mem_inn.2 ⟨⟨g, (C.over_lf g).ι_mul _⟩, by dsimp only; rw [C.mul_ι', mul_assoc, mul_assoc, mul_assoc]⟩⟩
  rw [e, MonoidHom.comp_apply, MonoidHom.comp_apply, cj_mat, cj_mat,
    show k⁻¹ * (k * g * k⁻¹) * k⁻¹⁻¹ = g by group, hg]

/-! ### Vanishing on `SL₂(O)` -/

/-- If conjugation by `M` preserves `SL₂(O)`, its lift preserves `σ` over `SL₂(O)`. -/
theorem exists_lft_σ {M : M2 F} (hM : ∀ g ∈ K F, cj M g ∈ K F) {g : G F} (hgK : g ∈ K F) :
    ∃ e f, (e, f) ∈ C.lft (cj M) ∧ e ∈ C.σ ∧ f ∈ C.σ ∧ C.Over e g := by
  let Q : Subgroup (E × E) := C.lft (cj M) ⊓ C.σ.prod C.σ
  have key : ∀ {u : F → G F} (hu : Par u) t, Sm 0 t → u t ∈ C.img Q := fun {u} hu t ht => by
    have aux : ∀ g ∈ K F, ∃ e f, (e, f) ∈ C.lft (cj M) ∧ e ∈ C.σ ∧ C.Over e g ∧
        ∃ f' ∈ C.σ, C.Over f' (cj M g) := fun g hg => by
      obtain ⟨e, heσ, he⟩ := C.σ_surj _ hg
      obtain ⟨f, hf⟩ := (C.isLift M).ex' he
      exact ⟨e, f, hf, heσ, he, C.σ_surj _ (hM _ hg)⟩
    obtain ⟨e, f, h1, heσ, he, f', hfσ, hf'⟩ := aux _ (C.dg_mem hu)
    obtain ⟨e₂, f₂, h2, heσ₂, he₂, f₂', hfσ₂, hf₂'⟩ := aux _ (hu.mem _ (C.sm_pre ht))
    have h3 := cm_mem h1 h2
    change (cm e e₂, cm f f₂) ∈ _ at h3
    rw [cm_congr ((C.isLift M).over' h1 he) hf' ((C.isLift M).over' h2 he₂) hf₂'] at h3
    refine mem_img.2 ⟨_, _, ⟨h3, cm_mem heσ heσ₂, cm_mem hfσ hfσ₂⟩, ?_⟩
    rw [← can_eq hu he he₂]; exact over_can hu t
  obtain ⟨e, f, ⟨h1, h2, h3⟩, he⟩ := mem_img.1 (K_le_of_un_lo (key par_un) (key par_lo) hgK)
  exact ⟨e, f, h1, h2, h3, he⟩

theorem tp_eq_zero_of_mem_K {M : M2 F} (hM : ∀ g ∈ K F, cj M g ∈ K F) {g : G F} (hgK : g ∈ K F)
    (hg : cj M g = g) : C.tp M g = 0 := by
  obtain ⟨e, f, h1, h2, h3, he⟩ := C.exists_lft_σ hM hgK
  have hf := (C.isLift M).over' h1 he
  rw [hg] at hf
  rw [hf.eq_of_σ he h3 h2] at h1
  exact eq_tp hg he (by rwa [ι_zero, one_mul])

end Cov

end TameCover

end
