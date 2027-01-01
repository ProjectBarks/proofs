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
public import DegreeSixKernel.CountCover.Mt.Cv.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The difference of a cover and its pullback along an endomorphism -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace CountCover.Mt

open Matrix Cov

namespace Cov

variable {G E : Type} [Group G] [Group E] {n : ℕ} (C : Cov G E n) (τ : G →* G)

/-- Pairs of lifts of `g` and `τ g`. -/
def graph : Subgroup (E × E) where
  carrier := {p | τ (C.θ p.1) = C.θ p.2}
  mul_mem' {p q} hp hq := by
    change τ (C.θ (p.1 * q.1)) = C.θ (p.2 * q.2)
    rw [map_mul, map_mul, map_mul, show τ (C.θ p.1) = _ from hp, show τ (C.θ q.1) = _ from hq]
  one_mem' := by change τ (C.θ 1) = C.θ 1; rw [map_one, map_one]
  inv_mem' {p} hp := by
    change τ (C.θ p.1⁻¹) = C.θ p.2⁻¹
    rw [map_inv, map_inv, map_inv, show τ (C.θ p.1) = _ from hp]

/-- The diagonal copy of the kernel. -/
def diagK : Subgroup (C.graph τ) where
  carrier := {p | ∃ a, p.1 = (C.ι a, C.ι a)}
  mul_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [Subgroup.coe_mul, ha, hb, ι_add]; rfl⟩
  one_mem' := ⟨0, by rw [ι_zero]; rfl⟩
  inv_mem' := by
    rintro p ⟨a, ha⟩
    exact ⟨-a, by rw [Subgroup.coe_inv, ha, ι_neg]; rfl⟩

theorem diagK_cen {p : C.graph τ} (hp : p ∈ C.diagK τ) (q : C.graph τ) : p * q = q * p := by
  obtain ⟨a, ha⟩ := hp
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ha]
  exact Prod.ext (C.cen a _).symm (C.cen a _).symm

instance : (C.diagK τ).Normal :=
  ⟨fun p hp q => by rwa [← C.diagK_cen τ hp q, mul_inv_cancel_right]⟩

/-- The total space of the difference cover. -/
def Diff : Type := C.graph τ ⧸ C.diagK τ

instance : Group (C.Diff τ) := inferInstanceAs (Group (C.graph τ ⧸ C.diagK τ))

theorem θ_ι_mul (a : ZMod n) (e : E) : C.θ (C.ι a * e) = C.θ e := by rw [map_mul, θ_ι, one_mul]

variable {C τ}

/-- The class of a pair. -/
def cls (e f : E) (h : τ (C.θ e) = C.θ f) : C.Diff τ :=
  QuotientGroup.mk (s := C.diagK τ) ⟨(e, f), h⟩

theorem cls_congr {e f e' f' : E} (h : τ (C.θ e) = C.θ f) (h' : τ (C.θ e') = C.θ f')
    (he : e = e') (hf : f = f') : cls e f h = cls e' f' h' := by subst he hf; rfl

theorem cls_mul {e f e' f' : E} (h : τ (C.θ e) = C.θ f) (h' : τ (C.θ e') = C.θ f') :
    cls e f h * cls e' f' h' = cls (e * e') (f * f') (by rw [map_mul, map_mul, map_mul, h, h']) := rfl

theorem cls_pow {e f : E} (h : τ (C.θ e) = C.θ f) (k : ℕ) :
    cls e f h ^ k = cls (e ^ k) (f ^ k) (by rw [map_pow, map_pow, map_pow, h]) := rfl

theorem exists_cls (d : C.Diff τ) : ∃ e f h, d = cls e f h := by
  induction d using QuotientGroup.induction_on with
  | H p => exact ⟨p.1.1, p.1.2, p.2, rfl⟩

/-- Equal shifts on both sides cancel. -/
theorem cls_shift {e f : E} (h : τ (C.θ e) = C.θ f) (a : ZMod n) :
    cls (C.ι a * e) (C.ι a * f) (by rw [C.θ_ι_mul, C.θ_ι_mul, h]) = cls e f h := by
  refine (QuotientGroup.eq (s := C.diagK τ)).2 ⟨-a, ?_⟩
  have k : ∀ e : E, (C.ι a * e)⁻¹ * e = C.ι (-a) := fun e => by
    rw [← C.cen, ι_neg]; group
  exact Prod.ext (k e) (k f)

theorem cls_eq_iff {e f e' f' : E} (h : τ (C.θ e) = C.θ f) (h' : τ (C.θ e') = C.θ f') :
    cls e f h = cls e' f' h' ↔ ∃ a, e' = C.ι a * e ∧ f' = C.ι a * f := by
  constructor
  · intro H
    obtain ⟨a, ha⟩ := (QuotientGroup.eq (s := C.diagK τ)).1 H
    have h1 : e⁻¹ * e' = C.ι a := congrArg Prod.fst ha
    have h2 : f⁻¹ * f' = C.ι a := congrArg Prod.snd ha
    exact ⟨a, by rw [← C.cen, ← h1]; group, by rw [← C.cen, ← h2]; group⟩
  · rintro ⟨a, rfl, rfl⟩
    exact (cls_shift h a).symm

variable (C τ) in
/-- The difference of the pullback of `C` along `τ` and `C`. -/
def diff : Cov G (C.Diff τ) n where
  θ := QuotientGroup.lift (C.diagK τ) (C.θ.comp ((MonoidHom.fst E E).comp (C.graph τ).subtype))
    (by rintro p ⟨a, ha⟩; change C.θ p.1.1 = 1; rw [ha]; exact C.θ_ι a)
  surj g := ⟨cls (C.lf g) (C.lf (τ g)) (by rw [θ_lf, θ_lf]), C.θ_lf g⟩
  ι a := cls 1 (C.ι a) (by rw [map_one, map_one, θ_ι])
  ι_add a b := cls_congr _ _ (mul_one 1).symm (C.ι_add a b)
  ι_inj a b h := by
    obtain ⟨c, h1, h2⟩ := (cls_eq_iff _ _).1 h
    rw [mul_one] at h1
    obtain rfl : c = 0 := C.ι_inj (h1.symm.trans C.ι_zero.symm)
    rw [ι_zero, one_mul] at h2
    exact C.ι_inj h2.symm
  cen a d := by
    obtain ⟨e, f, h, rfl⟩ := exists_cls d
    rw [cls_mul, cls_mul]
    exact cls_congr _ _ (by rw [one_mul, mul_one]) (C.cen a f)
  θ_ι _ := map_one C.θ
  ker d hd := by
    obtain ⟨e, f, h, rfl⟩ := exists_cls d
    change C.θ e = 1 at hd
    obtain ⟨a, rfl⟩ := C.ker e hd
    obtain ⟨b, rfl⟩ := C.ker f (by rw [← h, hd, map_one])
    refine ⟨b - a, (cls_eq_iff _ _).2 ⟨a, (mul_one _).symm, ?_⟩⟩
    rw [← ι_add, add_sub_cancel]

@[simp] theorem θ_cls {e f : E} (h : τ (C.θ e) = C.θ f) : (C.diff τ).θ (cls e f h) = C.θ e := rfl

theorem ι_mul_cls {e f : E} (h : τ (C.θ e) = C.θ f) (a : ZMod n) :
    (C.diff τ).ι a * cls e f h = cls e (C.ι a * f) (by rw [C.θ_ι_mul, h]) :=
  cls_congr _ _ (one_mul e) rfl

/-- The commutator pairing of the difference cover. -/
theorem cm_diff {g h : G} (hc : Commute g h) :
    (C.diff τ).cm g h = C.cm (τ g) (τ h) - C.cm g h := by
  refine cm_eq hc (e := cls (C.lf g) (C.lf (τ g)) (by rw [θ_lf, θ_lf]))
    (f := cls (C.lf h) (C.lf (τ h)) (by rw [θ_lf, θ_lf])) (C.θ_lf g) (C.θ_lf h) ?_
  rw [cls_mul, cls_mul, ι_mul_cls]
  refine ((cls_eq_iff _ _).2 ⟨C.cm g h, ?_, ?_⟩).symm
  · exact  cm_spec hc (C.θ_lf g) (C.θ_lf h)
  · rw [ι_ι, add_sub_cancel]
    exact cm_spec (hc.map τ) (C.θ_lf _) (C.θ_lf _)

/-- Canonical lifts in the difference cover. -/
theorem can_diff {F : Type} [DivisionRing F] [CharZero F] [NeZero n] {u v : F → G}
    (hu : Par u) (hv : Par v) (φ : F → F) (hφ : ∀ t, φ (dv n t) = dv n (φ t))
    (hτ : ∀ t, τ (u t) = v (φ t)) (t : F) :
    (C.diff τ).can u t = cls (C.can u t) (C.can v (φ t))
      (by rw [θ_can hu, θ_can hv, hτ]) := by
  have h : τ (C.θ (C.can u (dv n t))) = C.θ (C.can v (dv n (φ t))) := by
    rw [θ_can hu, θ_can hv, hτ, hφ]
  rw [can_eq (e := cls _ _ h) (θ_can hu _), cls_pow]
  exact cls_congr _ _ (can_eq (θ_can hu _)).symm (can_eq (θ_can hv _)).symm

/-- A homomorphism into the difference cover from two homomorphisms. -/
def clsHom {H : Type} [Group H] (s t : H →* E) (h : ∀ x, τ (C.θ (s x)) = C.θ (t x)) :
    H →* C.Diff τ :=
  MonoidHom.mk' (fun x => cls (s x) (t x) (h x)) fun x y => by
    rw [cls_mul]; exact cls_congr _ _ (map_mul s x y) (map_mul t x y)

open Classical in
/-- The class of `(e, e)` when `τ` fixes the image of `e`. -/
def same (e : E) : C.Diff τ :=
  if h : τ (C.θ e) = C.θ e then cls e e h else 1

theorem same_eq {e : E} (h : τ (C.θ e) = C.θ e) : same (C := C) (τ := τ) e = cls e e h := dite_eq_left h

theorem same_congr {e f : E} (h : τ (C.θ e) = C.θ e) (hef : C.θ e = C.θ f) :
    same (C := C) (τ := τ) e = same f := by
  obtain ⟨a, rfl⟩ := C.exists_ι hef
  rw [same_eq h, same_eq (by rwa [← hef])]
  exact cls_shift _ a

theorem same_mul {e f : E} (h : τ (C.θ e) = C.θ e) (h' : τ (C.θ f) = C.θ f) :
    same (C := C) (τ := τ) (e * f) = same e * same f := by
  rw [same_eq h, same_eq h', cls_mul, same_eq (by rw [map_mul, map_mul, h, h'])]

theorem same_one : same (C := C) (τ := τ) 1 = 1 := same_eq (by rw [map_one, map_one])

theorem θ_same {e : E} (h : τ (C.θ e) = C.θ e) : (C.diff τ).θ (same e) = C.θ e := by
  rw [same_eq h]; rfl

/-- `d` is the class of `(e, f)`. -/
def Rep (d : C.Diff τ) (e f : E) : Prop := ∃ h, d = cls e f h

theorem Rep.mul {d d' : C.Diff τ} {e f e' f' : E} (h : Rep d e f) (h' : Rep d' e' f') :
    Rep (d * d') (e * e') (f * f') := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact ⟨_, rfl⟩

theorem Rep.congr {d : C.Diff τ} {e f e' f' : E} (h : Rep d e f) (he : e = e') (hf : f = f') :
    Rep d e' f' := he ▸ hf ▸ h

end Cov

namespace St

variable {G E F : Type} [Group G] [Group E] [Field F] [CharZero F] {r n : ℕ} [NeZero n]
variable (Z : St G E F r n) (τ : G →* G) (a : Fin r → Fˣ)

/-- The difference cover in the same coordinates. -/
abbrev dst : St G (Z.C.Diff τ) F r n := ⟨Z.S, Z.C.diff τ⟩

/-- `τ` acts on transvections as conjugation by the diagonal matrix `a`. -/
def Tw : Prop := ∀ i j t, i ≠ j → τ (Z.S.x i j t) = Z.S.x i j (a i * t * ((a j)⁻¹ : Fˣ))

variable {Z τ a} (hT : Z.Tw τ a)
include hT

theorem Tw.X {i j : Fin r} (h : i ≠ j) (t : F) :
    Rep ((Z.dst τ).X i j t) (Z.X i j t) (Z.X i j (a i * t * ((a j)⁻¹ : Fˣ))) :=
  ⟨_, can_diff (F := F) (par h) (par h) (fun t => a i * t * ((a j)⁻¹ : Fˣ))
    (fun t => by rw [mul_dv, dv_mul]) (fun t => hT i j t h) t⟩

theorem Tw.W {i j : Fin r} (h : i ≠ j) (u : Fˣ) :
    Rep ((Z.dst τ).W i j u) (Z.W i j u) (Z.W i j (a i / a j * u)) := by
  refine (((hT.X h _).mul (hT.X h.symm _)).mul (hT.X h _)).congr rfl ?_
  have e1 : (a i : F) * u * ((a j)⁻¹ : Fˣ) = ((a i / a j * u : Fˣ) : F) := by
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]; ring
  have e2 : (a j : F) * -(u : F)⁻¹ * ((a i)⁻¹ : Fˣ) = -((a i / a j * u : Fˣ) : F)⁻¹ := by
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    rw [_root_.mul_inv_rev, inv_div]; ring
  rw [e1, e2]; rfl

theorem Tw.H {i j : Fin r} (h : i ≠ j) (u : Fˣ) :
    Rep ((Z.dst τ).H i j u) (Z.H i j u) (Z.H i j (a i / a j * u) * (Z.H i j (a i / a j))⁻¹) := by
  refine ((hT.W h u).mul (hT.W h (-1))).congr rfl ?_
  rw [← W_W h, ← W_neg h, mul_neg_one]

theorem Tw.fix_h {i j : Fin r} (h : i ≠ j) (u : Fˣ) : τ (Z.h i j u) = Z.h i j u := by
  obtain ⟨H, -⟩ := hT.H h u
  have h1 := (dg_H (Z := Z) h (a i / a j * u)).mul' (dg_H h (a i / a j)).inv'
  rw [θ_H h] at H
  rw [H]
  refine Z.S.inj ((h1.trans ?_))
  rw [dgG_h h]
  congr 1
  funext l
  unfold ha
  split_ifs
  · rw [mul_comm _ u, mul_inv_cancel_right]
  · rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  · rw [inv_one, mul_one]

/-- The difference cover splits. -/
theorem Tw.exists_section (hG : Z.S.Gen) :
    ∃ s : G →* Z.C.Diff τ, ∀ g, (Z.C.diff τ).θ (s g) = g := by
  refine (Z.dst τ).exists_section_of_sy hG fun s t => ?_
  change (Z.C.diff τ).cm (Z.h Z.i0 Z.i2 s) (Z.h Z.i0 Z.i1 t) = 0
  rw [cm_diff ((dgG_h Z.n02 s).comm (dgG_h Z.n01 t) fun _ => mul_comm _ _), hT.fix_h Z.n02,
    hT.fix_h Z.n01, sub_self]

omit hT in
theorem fix_lf {g : G} (hg : τ g = g) : τ (Z.C.θ (Z.C.lf g)) = Z.C.θ (Z.C.lf g) := by
  rw [θ_lf, hg]

omit hT in
/-- `s g` differs from the class of `(e, e)` by `c`. -/
def Sh (Z : St G E F r n) (s : G →* Z.C.Diff τ) (g : G) (c : ZMod n) : Prop :=
  τ g = g ∧ s g = (Z.C.diff τ).ι c * same (Z.C.lf g)

omit hT in
theorem Sh.of {s : G →* Z.C.Diff τ} {g : G} {e : E} {c : ZMod n} (hg : τ g = g)
    (he : Z.C.θ e = g) (H : s g = (Z.C.diff τ).ι c * same e) : Z.Sh s g c :=
  ⟨hg, by rw [same_congr (fix_lf hg) (f := e) ((Z.C.θ_lf g).trans he.symm)]; exact H⟩

omit hT in
theorem Sh.mul {s : G →* Z.C.Diff τ} {g g' : G} {c c' : ZMod n} (h : Z.Sh s g c)
    (h' : Z.Sh s g' c') : Z.Sh s (g * g') (c + c') := by
  refine Sh.of (by rw [map_mul, h.1, h'.1]) (e := Z.C.lf g * Z.C.lf g')
    (by rw [map_mul, θ_lf, θ_lf]) ?_
  rw [map_mul, h.2, h'.2, same_mul (fix_lf h.1) (fix_lf h'.1), mul_assoc, (Z.C.diff τ).mul_ι,
    ι_ι]

/-- The shift on the diagonal torus is the pairing with `a`. -/
theorem Tw.sh {s : G →* Z.C.Diff τ} (hs : ∀ g, (Z.C.diff τ).θ (s g) = g)
    {g : G} {x : Fin r → Fˣ} (hg : Z.DgF (RingHom.id F) g x) (hx : ∏ l, x l = 1) :
    Z.Sh s g (∑ l, Z.sy (a l) (x l)) := by
  refine dgF_ind (fun g x => Z.Sh s g (Z.pr (RingHom.id F) a x)) ?_
    (fun g x g2 x2 _ _ e1 e2 => by rw [pr_mul_right]; exact e1.mul e2) (fun j u hj => ?_) hg hx
  · rw [pr_one_right]
    refine Sh.of (map_one τ) (e := 1) (map_one _) ?_
    rw [map_one, ι_zero, one_mul, same_one]
  · obtain ⟨H, hH⟩ := hT.H hj u
    have hX : ∀ i j t, i ≠ j → s (Z.S.x i j t) = (Z.dst τ).X i j t := fun i j t h => by
      rw [St.X, can_eq (e := s (Z.S.x i j (dv n t))) (hs _), ← map_pow, (par (Z := Z) h).pow,
        n_mul_dv]
    have hS : s (Z.h Z.i0 j u) = (Z.dst τ).H Z.i0 j u := by
      simp only [St.h, St.H, St.W, map_mul, hX _ _ _ hj, hX _ _ _ hj.symm]
    have hd : Z.H Z.i0 j (a Z.i0 / a j * u) * (Z.H Z.i0 j (a Z.i0 / a j))⁻¹ =
        Z.C.ι (Z.cf (RingHom.id F) (a Z.i0 / a j) u) * Z.H Z.i0 j u := by
      rw [show Z.C.ι (Z.cf (RingHom.id F) (a Z.i0 / a j) u) = Z.dft Z.i0 j (a Z.i0 / a j) u from
        (dft_um hj _ _).symm, dft, inv_mul_cancel_right]
    refine Sh.of (g := Z.h Z.i0 j u) (hT.fix_h hj u) (θ_H hj u) ?_
    rw [pr_ha_right hj, ← (Z.symF _).div_left, hS, hH, same_eq (by rw [θ_H hj, hT.fix_h hj]),
      ι_mul_cls]
    exact cls_congr _ _ rfl hd

end St

end CountCover.Mt

end
end
