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
public import TernaryKernel.Central.Dec
public import TernaryKernel.Cover.Main
public import TernaryKernel.Planes.HIso

/-!
# Restriction of the central extension to `H = SL₁(D)`

Pulling the extension back along `H(𝔸) → G(𝔸)` and applying the argument of
Prasad–Rapinchuk for `SL₁(D)` shows that it splits over `H_v` at almost every place.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace CoreLib.NC

open TernaryKernel
open OrbitLib (Ksub finite_dvd)
open PlaneLib (alg hSetup hBg hHom hLoc hLoc_inj mem_range_hLoc toLoc_hHom sh inK_hLoc finite_sh
  inK_hLoc_iff)
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

theorem ne_p (v : (hSetup Z).Out) : (v.1 : Place) ≠ Z.p := fun h =>
  v.2 (Finset.mem_singleton.2 h)

theorem notMem_S {v : Place} (hv : v ≠ Z.p) : v ∉ (hSetup Z).S := fun h =>
  hv (Finset.mem_singleton.1 h)

/-- The component at `v` of an element of `H(𝔸)`. -/
def hc (Y : Full.Completion (hSetup Z)) (v : Place) (a : Y.A) : Z.Gv v :=
  hLoc Z v (QMetaplectic.cmp (Z := hSetup Z) v a)

theorem hc_out (Y : Full.Completion (hSetup Z)) (v : (hSetup Z).Out) (a : Y.A) :
    hc Y v.1 a = hLoc Z v.1 (Y.comp v a) := by
  rw [hc, QMetaplectic.cmp_out]

theorem exists_hc (Y : Full.Completion (hSetup Z)) (a : Y.A) :
    ∃ x : X.A, ∀ v, X.comp v x = hc Y v a := by
  refine (X.range _).2 ((((Full.Group.finite_bad a).image Subtype.val).union
    (finite_sh Z)).subset fun v hv => ?_)
  by_contra h
  rw [Set.mem_union, not_or] at h
  refine hv ?_
  by_cases hp : v = Z.p
  · subst hp; exact PlaneLib.inK_at_p _ _
  · let w : (hSetup Z).Out := ⟨v, notMem_S hp⟩
    have hw : (hSetup Z).InK v 0 (Y.comp w a) := not_not.1 fun h' => h.1 ⟨w, h', rfl⟩
    rw [hc_out Y w]
    exact (inK_hLoc_iff hp (not_not.1 h.2) 0 _).2 hw

variable (X) in
/-- The embedding `H(𝔸) → G(𝔸)`. -/
def hA (Y : Full.Completion (hSetup Z)) : Y.A →* X.A :=
  MonoidHom.mk' (fun a => (exists_hc (X := X) Y a).choose) fun a b => X.ext _ _ fun v => by
    rw [map_mul, (exists_hc (X := X) Y _).choose_spec, (exists_hc (X := X) Y _).choose_spec,
      (exists_hc (X := X) Y _).choose_spec, hc, hc, hc, QMetaplectic.cmp_mul, map_mul]

theorem comp_hA (Y : Full.Completion (hSetup Z)) (v : Place) (a : Y.A) :
    X.comp v (hA X Y a) = hc Y v a := (exists_hc (X := X) Y a).choose_spec v

theorem hA_inj (Y : Full.Completion (hSetup Z)) : Function.Injective (hA X Y) := fun a b h =>
  Y.ext _ _ fun v => hLoc_inj (ne_p v) (by
    rw [← hc_out, ← hc_out, ← comp_hA (X := X), ← comp_hA, h])

theorem hA_incl (Y : Full.Completion (hSetup Z)) (v : (hSetup Z).Out)
    (g : (hSetup Z).Gv v.1) : hA X Y (Y.incl v g) = X.incl v.1 (hLoc Z v.1 g) :=
  X.ext _ _ fun w => by
    rw [comp_hA]
    by_cases hw : w = v.1
    · subst hw; rw [hc_out, Y.comp_incl, X.comp_incl]
    rw [X.comp_incl_ne _ _ hw]
    by_cases hp : w = Z.p
    · subst hp; exact PlaneLib.gv_p _
    · rw [hc_out Y ⟨w, notMem_S hp⟩, Y.comp_incl_ne _ _ (fun e => hw (congrArg Subtype.val e)),
        map_one]

theorem hA_ι (Y : Full.Completion (hSetup Z)) (g : (hSetup Z).G) :
    hA X Y (Y.θ (Y.ι g)) = X.θ (X.ι (hHom Z g)) := X.ext _ _ fun w => by
  rw [comp_hA, X.θ_ι, toLoc_hHom]
  by_cases hp : w = Z.p
  · subst hp; rw [PlaneLib.gv_p (hc Y _ _), PlaneLib.gv_p (hLoc Z _ _)]
  · rw [hc, QMetaplectic.cmp_ι (notMem_S hp)]

/-- The pullback of a cover along a homomorphism. -/
abbrev pb {A B E : Type} [Group A] [Group B] [Group E] (C : Cov A E q) (f : B →* A) :
    Subgroup E := f.range.comap C.θ

section Pb

variable {A E : Type} [Group A] [Group E] (C : Cov A E q)

/-- The projection of the pullback. -/
def pbProj {B : Type} [Group B] (f : B →* A) (hf : Function.Injective f) : pb C f →* B :=
  (MonoidHom.ofInjective hf).symm.toMonoidHom.comp
    ((C.θ.comp (pb C f).subtype).codRestrict f.range fun e => e.2)

theorem pbProj_spec {B : Type} [Group B] (f : B →* A) (hf : Function.Injective f)
    (e : pb C f) : f (pbProj C f hf e) = C.θ e :=
  MonoidHom.apply_ofInjective_symm hf _

theorem pbProj_eq {B : Type} [Group B] {f : B →* A} (hf : Function.Injective f)
    {e : pb C f} {b : B} (h : C.θ e = f b) : pbProj C f hf e = b :=
  hf ((pbProj_spec C f hf e).trans h)

/-- The element of the kernel in the pullback. -/
def pbEmb {B : Type} [Group B] (f : B →* A) (t : ZMod q) : pb C f :=
  ⟨C.ι t, 1, (map_one f).trans (C.θ_ι t).symm⟩

/-- The pullback of a cover to the adelic group of a quaternion algebra. -/
abbrev mkHQ {Q : Full.Setup} (Y : Full.Completion Q) (hq : q.Prime) (f : Y.A →* A)
    (hf : Function.Injective f) (σ : Subgroup E) (hσ : C.Inj σ) (l : Q.Lev)
    (hl : ∀ a ∈ Full.Group.Kl Y l, ∃ e ∈ σ, C.θ e = f a) (gl : Q.G →* E)
    (hgl : ∀ g, C.θ (gl g) = f (Y.θ (Y.ι g))) (B : Finset (Full.Place Q.k)) :
    HQm.HQ Y q where
  prime := hq
  Ext := pb C f
  proj := pbProj C f hf
  emb := pbEmb C f
  emb_add a b := Subtype.ext (C.ι_add a b)
  cen a e := Subtype.ext (C.cen a e)
  emb_inj _ _ h := C.ι_inj (congrArg Subtype.val h)
  proj_emb a := pbProj_eq C hf ((C.θ_ι a).trans (map_one f).symm)
  ker e h := by
    obtain ⟨a, ha⟩ := C.ker e (by rw [← pbProj_spec C f hf, h, map_one])
    exact ⟨a, Subtype.ext ha⟩
  surj a := ⟨⟨C.lf (f a), a, (C.θ_lf _).symm⟩, pbProj_eq C hf (C.θ_lf _)⟩
  σ := σ.comap (pb C f).subtype
  σ_inj a h := hσ a h
  lev := l
  cover_σ {a} h := by
    obtain ⟨e, he, he'⟩ := hl a h
    exact ⟨⟨e, a, he'.symm⟩, he, pbProj_eq C hf he'⟩
  gl := gl.codRestrict _ fun g => ⟨_, (hgl g).symm⟩
  proj_gl g := pbProj_eq C hf (hgl g)
  extra := B

end Pb

theorem inj_range {A G E : Type} [Group A] [Group G] [Group E] {C : Cov A E q} (s : G →* E)
    (j : G →* A) (hj : Function.Injective j) (hs : ∀ g, C.θ (s g) = j g) : C.Inj s.range :=
  Cov.inj_of (by
    rintro _ ⟨g, rfl⟩ h
    rw [hj ((hs g).symm.trans (h.trans (map_one j).symm)), map_one])

/-- Outside a finite set the extension splits over `H_v`. -/
theorem exists_hsplit (P : PQ X q) : ∃ B : Finset Place, ∀ v ∉ B,
    ∃ τ : Subgroup P.Ext, P.cov.Inj τ ∧
      ∀ g, InH (Z.lval g) → ∃ e ∈ τ, P.cov.θ e = X.incl v g := by
  obtain ⟨Y⟩ := (hBg Z).grp.1
  let B : Finset Place := ((finite_dvd P.lev_ne).union ((finite_sh Z).insert Z.p)).toFinset
  have hB : ∀ v, v ∈ B ↔ v.prime ∣ P.lev ∨ v = Z.p ∨ sh Z v ≠ 0 := fun v =>
    Set.Finite.mem_toFinset _
  obtain ⟨l, hl⟩ := Full.Group.exists_lev (Z := hSetup Z) (B.subtype (· ∉ (hSetup Z).S))
    fun v => P.lev.factorization (Place.prime v.1) + sh Z v.1
  have hl' : ∀ a ∈ Full.Group.Kl Y l, hA X Y a ∈ X.Kn P.lev := fun a ha v => by
    rw [comp_hA]
    by_cases hp : v = Z.p
    · subst hp; exact PlaneLib.inK_at_p _ _
    let w : (hSetup Z).Out := ⟨v, notMem_S hp⟩
    have hw : (hSetup Z).InK v (Full.expo v l.1) (Y.comp w a) := Full.Group.mem_Kl.1 ha w
    rw [hc_out Y w]
    refine inK_hLoc hp ?_
    by_cases hv : v ∈ B
    · exact Full.Group.inK_mono (hl w (Finset.mem_subtype.2 hv)) hw
    · rw [hB, not_or, not_or, not_not] at hv
      rw [Nat.factorization_eq_zero_of_not_dvd hv.1, hv.2.2]
      exact Full.Group.inK_mono (Nat.zero_le _) hw
  obtain ⟨B', hB'⟩ := HQm.exists_loc_split (mkHQ P.cov Y P.prime (hA X Y) (hA_inj Y) P.σ
    P.inj_σ l (fun a ha => P.exists_σ (hl' a ha)) (P.gl.comp (hHom Z))
    (fun g => (hA_ι Y g).symm) B) (hBg Z) (QLib.semiAb _ (hBg Z)) (QLib.locExt _ (hBg Z))
    (QLib.recip _)
  refine ⟨insert Z.p B', fun v hv => ?_⟩
  rw [Finset.mem_insert, not_or] at hv
  let w : (hSetup Z).Out := ⟨v, notMem_S hv.1⟩
  obtain ⟨s₀, hs₀⟩ := hB' w hv.2
  let s : (hSetup Z).Gv v →* P.Ext := (pb P.cov (hA X Y)).subtype.comp s₀
  have hs : ∀ g, P.cov.θ (s g) = X.incl v (hLoc Z v g) := fun g =>
    (pbProj_spec P.cov _ (hA_inj Y) (s₀ g)).symm.trans
      ((congrArg (hA X Y) (hs₀ g)).trans (hA_incl Y w g))
  refine ⟨s.range, inj_range s ((X.incl v).comp (hLoc Z v))
    ((incl_inj v).comp (hLoc_inj hv.1)) hs, fun g hg => ?_⟩
  obtain ⟨u, rfl⟩ := (mem_range_hLoc hv.1 g).2 hg
  exact ⟨s u, ⟨u, rfl⟩, hs u⟩

end CoreLib.NC

end
