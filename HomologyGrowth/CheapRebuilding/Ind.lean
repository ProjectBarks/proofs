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

public import HomologyGrowth.CheapRebuilding.Build

@[expose] public section

/-!
# Free complexes and induced resolutions
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

variable {B C : Type} {G : Type} [Group G]

/-- Equivariant extension from `G × I`. -/
def fext {I : Type} (A : Act G C) (v : I → Ch C) : Mp (G × I) C := lin fun x => A.L x.1 (v x.2)

theorem fext_bs {I : Type} (A : Act G C) (v : I → Ch C) (g : G) (i : I) :
    fext A v (bs (g, i)) = A.L g (v i) := by simp [fext]
theorem fext_one {I : Type} (A : Act G C) (v : I → Ch C) (i : I) : fext A v (bs (1, i)) = v i := by
  simp [fext]
theorem fext_eqv {I : Type} (A : Act G C) (v : I → Ch C) : Eqv (Act.free G I) A (fext A v) :=
  eqv_of fun g ⟨h, i⟩ => by
    change fext A v (bs (g * h, i)) = _; rw [fext_bs, fext_bs, Act.L_mul]

theorem free_congr {I : Type} {A : Act G C} {f f' : Mp (G × I) C} (hf : Eqv (Act.free G I) A f)
    (hf' : Eqv (Act.free G I) A f') (h : ∀ i, f (bs (1, i)) = f' (bs (1, i))) (c : Ch (G × I)) :
    f c = f' c := mp_apply_ext (fun ⟨g, i⟩ => by
  have e : ((g, i) : G × I) = (Act.free G I).sm g (1, i) := by simp [Act.free]
  rw [e, hf.bs, hf'.bs, h]) c

theorem free_supp {I : Type} {A : Act G C} {v : I → Ch C} {p : C → Prop}
    (hp : ∀ g c, p c → p (A.sm g c)) {i : I} (h : Supp p (v i)) (g : G) :
    Supp p (fext A v (bs (g, i))) := by rw [fext_bs]; exact supp_push _ h fun c => hp g c

theorem free_isFree {I : Type} (x : G × I) (g : G) (h : (Act.free G I).sm g x = x) : g = 1 := by
  obtain ⟨k, i⟩ := x
  simpa [Act.free] using h

theorem free_fin {I : Type} [Finite I] : Finite (Act.free G I).Orb :=
  Act.finite_orb _ (fun i => (1, i)) fun ⟨g, i⟩ => ⟨i, g, by simp [Act.free]⟩

/-- A free complex on `G × I`. -/
abbrev fcx {I : Type} (deg : I → ℕ) (d : I → Ch (G × I)) : Cx G :=
  ⟨G × I, Act.free G I, fun x => deg x.2, fext (Act.free G I) d⟩

theorem fcx_good {I : Type} {deg : I → ℕ} {d : I → Ch (G × I)}
    (h : ∀ i, Supp (fun x => deg x.2 + 1 = deg i) (d i))
    (sq : ∀ i, fext (Act.free G I) d (d i) = 0) : (fcx deg d).Good where
  cx := ⟨fun ⟨g, i⟩ => free_supp (p := fun x : G × I => deg x.2 + 1 = deg i + 0)
      (fun _ _ h => h) (h i) g,
    free_congr (f := fext (Act.free G I) d ∘ₗ fext (Act.free G I) d) (f' := 0)
      ((fext_eqv _ _).comp (fext_eqv _ _)) eqv_zero fun i => by
        rw [LinearMap.comp_apply, fext_one, sq]; rfl⟩
  inv _ _ := rfl
  eqv := fext_eqv _ _

namespace Cx

/-! ### Coordinates on a free complex -/

/-- Orbits of positive degree. -/
def Pos (X : Cx G) : Type := {o : X.A.Orb // X.deg (X.A.out o) ≠ 0}

variable {X Y : Cx G}

def Pos.rep (o : X.Pos) : X.B := X.A.out o.1
def Pos.deg (o : X.Pos) : ℕ := X.deg o.rep
def Pos.cell (x : G × X.Pos) : X.B := X.A.sm x.1 x.2.rep

theorem Pos.deg_pos (o : X.Pos) : 1 ≤ o.deg := Nat.pos_of_ne_zero o.2

instance [Finite X.A.Orb] : Finite X.Pos := inferInstanceAs (Finite {o : X.A.Orb // _})

theorem Pos.cell_deg (hX : X.Good) (x : G × X.Pos) : X.deg (Pos.cell x) = x.2.deg := hX.inv _ _

theorem Pos.cell_sm (g : G) (x : G × X.Pos) :
    Pos.cell ((Act.free G X.Pos).sm g x) = X.A.sm g (Pos.cell x) := X.A.mul _ _ _

theorem Pos.orb_cell (x : G × X.Pos) : X.A.orb (Pos.cell x) = x.2.1 := by
  rw [Pos.cell, Act.orb_sm, Pos.rep, Act.orb_out]

theorem Pos.cell_inj (hF : X.Free) : Function.Injective (Pos.cell (X := X)) := by
  rintro ⟨g, o⟩ ⟨h, o'⟩ e
  have : o = o' := Subtype.ext (by rw [← Pos.orb_cell (g, o), e, Pos.orb_cell])
  subst this
  have := hF o.rep o.2 (h⁻¹ * g) (by
    change X.A.sm g o.rep = X.A.sm h o.rep at e
    rw [X.A.mul, e, X.A.sm_inv'])
  rw [inv_mul_eq_one] at this; rw [this]

theorem Pos.exists_cell (hX : X.Good) {b : X.B} (hb : X.deg b ≠ 0) : ∃ x, Pos.cell x = b :=
  ⟨(X.A.tr b, ⟨X.A.orb b, by rwa [hX.deg_out]⟩), X.A.sm_tr b⟩

variable (X) in
def unco : Mp (G × X.Pos) X.B := push Pos.cell
variable (X) in
def co : Mp X.B (G × X.Pos) := pull Pos.cell

theorem co_unco (hF : X.Free) (c : Ch (G × X.Pos)) : X.co (X.unco c) = c :=
  pull_push (Pos.cell_inj hF) c
theorem co_cell (hF : X.Free) (x : G × X.Pos) : X.co (bs (Pos.cell x)) = bs x :=
  pull_bs (Pos.cell_inj hF) x
theorem unco_co (hX : X.Good) {c : Ch X.B} (hc : Supp (fun b => X.deg b ≠ 0) c) :
    X.unco (X.co c) = c := push_pull_eq (hc.mono fun _ => Pos.exists_cell hX)
theorem co_zero (hX : X.Good) {c : Ch X.B} (hc : X.Hm 0 c) : X.co c = 0 :=
  hc.congr X.co 0 fun b hb => pull_out fun ⟨x, e⟩ => x.2.2 (by
    change x.2.deg = 0; rw [← Pos.cell_deg hX, e, hb])
theorem supp_unco (hX : X.Good) (c : Ch (G × X.Pos)) : Supp (fun b => X.deg b ≠ 0) (X.unco c) :=
  supp_push (p := fun _ => True) _ (fun _ _ => trivial) fun x _ => by
    rw [Pos.cell_deg hX]; exact x.2.2
theorem hm_unco (hX : X.Good) {r : ℕ} {c : Ch (G × X.Pos)} (hc : CheapRebuilding.Hm (fun x => x.2.deg) r c) :
    X.Hm r (X.unco c) := supp_push _ hc fun x h => (Pos.cell_deg hX x).trans h
theorem hm_co (hX : X.Good) (hF : X.Free) {r : ℕ} {c : Ch X.B} (hc : X.Hm r c) :
    CheapRebuilding.Hm (fun x => x.2.deg) r (X.co c) :=
  (supp_pull (Pos.cell_inj hF) hc).mono fun x h => (Pos.cell_deg hX x).symm.trans h
theorem unco_eqv : Eqv (Act.free G X.Pos) X.A X.unco := eqv_push _ Pos.cell_sm
theorem co_eqv (hX : X.Good) (hF : X.Free) : Eqv X.A (Act.free G X.Pos) X.co := eqv_of fun g b => by
  by_cases hb : X.deg b = 0
  · rw [co_zero hX ((hm_bs _ b).cast hb), co_zero hX ((hm_bs _ _).cast ((hX.inv g b).trans hb)),
      map_zero]
  · obtain ⟨x, rfl⟩ := Pos.exists_cell hX hb
    rw [← Pos.cell_sm, co_cell hF, co_cell hF, Act.L_single]

/-- The augmentation coefficient of a generator. -/
def Pos.aug (o : X.Pos) : ℤ := if o.deg = 1 then tot (X.d (bs o.rep)) else 0

theorem unco_co_d (hX : X.Good) (hF : X.Free) {r : ℕ} {c : Ch (G × X.Pos)}
    (hc : CheapRebuilding.Hm (fun x => x.2.deg) (r + 2) c) : X.unco (X.co (X.d (X.unco c))) = X.d (X.unco c) :=
  unco_co hX (Supp.mono (hX.cx.hm (hm_unco hX hc)) fun _ h => by omega)

theorem co_d_one (hX : X.Good) {c : Ch (G × X.Pos)}
    (hc : CheapRebuilding.Hm (fun x => x.2.deg) 1 c) : X.co (X.d (X.unco c)) = 0 :=
  co_zero hX (hX.cx.hm (hm_unco hX hc))

/-- Differential in coordinates. -/
def Pos.d (o : X.Pos) : Ch (G × X.Pos) := X.co (X.d (bs o.rep))

theorem fext_d (hX : X.Good) (hF : X.Free) (c : Ch (G × X.Pos)) :
    fext (Act.free G X.Pos) Pos.d c = X.co (X.d (X.unco c)) :=
  free_congr (f' := X.co ∘ₗ X.d ∘ₗ X.unco) (fext_eqv _ _)
    ((co_eqv hX hF).comp (hX.eqv.comp unco_eqv)) (fun o => by
      simp [fext_one, Pos.d, unco, Pos.cell, X.A.one]) c

/-- Augmentation in coordinates. -/
def augc (X : Cx G) : Ch (G × X.Pos) →ₗ[ℤ] ℤ := lin fun x => x.2.aug

theorem augc_eq (hX : X.Good) {c : Ch (G × X.Pos)} (hc : CheapRebuilding.Hm (fun x => x.2.deg) 1 c) :
    X.augc c = tot (X.d (X.unco c)) := hc.congr X.augc (tot ∘ₗ X.d ∘ₗ X.unco) fun x hx => by
  simp only [augc, lin_single, one_smul, Pos.aug, ite_eq_left hx, LinearMap.comp_apply, unco,
    push_single, Pos.cell, hX.eqv.bs, Act.L, tot_push]

theorem augc_zero {r : ℕ} {c : Ch (G × X.Pos)} (hc : CheapRebuilding.Hm (fun x => x.2.deg) (r + 2) c) :
    X.augc c = 0 := hc.congr X.augc 0 fun x hx => by simp [augc, Pos.aug, hx]

/-- Exactness in coordinates. -/
theorem ex_co0 (hX : X.Good) (hF : X.Free) (aX : X.Aug) (h : X.ExAt 0) :
    ∃ c, CheapRebuilding.Hm (fun x => x.2.deg) 1 c ∧ X.augc c = 1 := by
  obtain ⟨z, hz, tz⟩ := aX.exists0 1
  obtain ⟨c, hc, rfl⟩ := h z hz (hX.cx.hm0 hz)
  have e := unco_co hX (Supp.mono hc fun _ h => by omega)
  refine ⟨_, hm_co hX hF hc, ?_⟩
  rw [augc_eq hX (hm_co hX hF hc), e, tz]

theorem ex_co (hX : X.Good) (hF : X.Free) (aX : X.Aug) {r : ℕ} (h : X.ExAt (r + 1))
    {z : Ch (G × X.Pos)} (hz : CheapRebuilding.Hm (fun x => x.2.deg) (r + 1) z)
    (hd : X.co (X.d (X.unco z)) = 0) (ha : X.augc z = 0) :
    ∃ c, CheapRebuilding.Hm (fun x => x.2.deg) (r + 2) c ∧ X.co (X.d (X.unco c)) = z := by
  have hd' : X.d (X.unco z) = 0 := by
    rcases r with _ | r
    · rw [augc_eq hX hz] at ha
      exact aX.ext0 (hX.cx.hm (hm_unco hX hz)) Supp.zero (by rw [ha, map_zero])
    · rw [← unco_co_d hX hF hz, hd, map_zero]
  obtain ⟨c, hc, e⟩ := h _ (hm_unco hX hz) hd'
  exact ⟨_, hm_co hX hF hc, by rw [unco_co hX (Supp.mono hc fun _ h => by omega), e, co_unco hF]⟩

end Cx

/-! ### Decompositions into summands -/

/-- A decomposition of the basis `B` into pieces indexed by `K`, each piece being a copy of
`E k`. -/
structure Dec (B K : Type) (E : K → Type) where
  emb : ∀ k, E k → B
  key : B → K
  key_emb : ∀ k e, key (emb k e) = k
  inj : ∀ k, Function.Injective (emb k)
  surj : ∀ b, ∃ e, emb (key b) e = b

namespace Dec
variable {K : Type} {E : K → Type} (D : Dec B K E)

def ι (k : K) : Mp (E k) B := push (D.emb k)
def π (k : K) : Mp B (E k) := pull (D.emb k)

theorem π_ι (k : K) (c : Ch (E k)) : D.π k (D.ι k c) = c := pull_push (D.inj k) c

theorem ι_π (k : K) (c : Ch B) : D.ι k (D.π k c) = pr (fun b => D.key b = k) c := by
  rw [ι, π, push_pull]
  refine pr_congr (fun b => ⟨?_, ?_⟩) c
  · rintro ⟨e, rfl⟩; exact D.key_emb k e
  · rintro rfl; exact D.surj b

theorem supp_ι (k : K) (c : Ch (E k)) : Supp (fun b => D.key b = k) (D.ι k c) :=
  supp_push (p := fun _ => True) _ (fun _ _ => trivial) fun e _ => D.key_emb k e

theorem total (c : Ch B) : ∑ k ∈ c.support.image D.key, D.ι k (D.π k c) = c := by
  simp only [ι_π]
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : c b = 0
  · simp [pr_apply, hb]
  · rw [Finset.sum_eq_single_of_mem (D.key b)
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hb))
      fun k _ hk => by rw [pr_apply, ite_eq_right (Ne.symm hk)]]
    rw [pr_apply, ite_eq_left rfl]

theorem π_comm {d : Mp B B} (d' : ∀ k, Mp (E k) (E k))
    (h : ∀ k c, d (D.ι k c) = D.ι k (d' k c)) (k : K) (c : Ch B) :
    D.π k (d c) = d' k (D.π k c) := by
  refine mp_apply_ext (f := D.π k ∘ₗ d) (g := d' k ∘ₗ D.π k) (fun b => ?_) c
  obtain ⟨e, he⟩ := D.surj b
  generalize D.key b = k' at e he
  subst he
  simp only [LinearMap.comp_apply]
  rw [show bs (D.emb k' e) = D.ι k' (bs e) from (push_single _ _ _).symm]
  rw [h]
  by_cases hk : k' = k
  · subst hk; rw [π_ι, π_ι]
  · have z : ∀ c, D.π k (D.ι k' c) = 0 := fun c => push_inj (D.inj k) (by
      change D.ι k _ = _
      rw [ι_π, map_zero]
      exact (Supp.and (supp_pr _ _) (Supp.restrict (D.supp_ι k' c))).eq_zero
        fun _ hh => hk (hh.2.symm.trans hh.1))
    rw [z, z, map_zero]

theorem π_ι_ne {k k' : K} (hk : k' ≠ k) (c : Ch (E k')) : D.π k (D.ι k' c) = 0 :=
  push_inj (D.inj k) (by
      change D.ι k _ = _
      rw [ι_π, map_zero]
      exact (Supp.and (supp_pr _ _) (Supp.restrict (D.supp_ι k' c))).eq_zero
        fun _ hh => hk (hh.2.symm.trans hh.1))

theorem ind (P : Ch B → Prop) (h0 : P 0) (hadd : ∀ c d, P c → P d → P (c + d))
    (h : ∀ k c, P (D.ι k c)) (c : Ch B) : P c := by
  rw [← D.total c]; exact Finset.sum_induction _ P hadd h0 fun k _ => h k _

/-- Exactness may be checked piece by piece. -/
theorem exists_fill {p : B → Prop} {d : Mp B B} (z : Ch B)
    (h : ∀ k, ∃ c, Supp p (D.ι k c) ∧ d (D.ι k c) = D.ι k (D.π k z)) :
    ∃ c, Supp p c ∧ d c = z := by
  choose c hc using h
  refine ⟨∑ k ∈ z.support.image D.key, D.ι k (c k), Supp.sum _ _ fun k _ => (hc k).1, ?_⟩
  rw [map_sum]; simp only [(hc _).2]; exact D.total z

end Dec

namespace Cx

/-! ### Sums of induced resolutions -/

/-- A finite partial free resolution, exact in degrees `< n`. -/
structure Res (X : Cx G) (n : ℕ) : Prop where
  good : X.Good
  free : X.Free
  aug : X.Aug
  fin : X.Fin'
  top : X.Top n
  ex : X.Ex n

section ind
variable {J : Type} (X : Cx G) (x : J → X.B) (R : ∀ j, Cx (X.A.stab (x j))) (s : ℕ)

/-- Generators of the induced complex. -/
abbrev IndI : Type := Σ j, (R j).Pos

/-- The induced complex, with the generator of degree `r` placed in degree `r + s - 1`. -/
abbrev indC : Cx G :=
  fcx (I := IndI X x R) (fun i => i.2.deg + s - 1) fun i =>
    push (fun y : X.A.stab (x i.1) × (R i.1).Pos => ((y.1 : G), (⟨i.1, y.2⟩ : IndI X x R))) i.2.d

/-- The augmentation of the induced complex. -/
def indE : Mp (G × IndI X x R) X.B := fext X.A fun i => i.2.aug • bs (x i.1)

abbrev IndK : Type := Σ j, G ⧸ X.A.stab (x j)

def indDec : Dec (G × IndI X x R) (IndK X x) (fun k => X.A.stab (x k.1) × (R k.1).Pos) where
  emb k y := (k.2.out * y.1, ⟨k.1, y.2⟩)
  key b := ⟨b.2.1, (b.1 : G ⧸ X.A.stab (x b.2.1))⟩
  key_emb k e := by
    obtain ⟨j, c⟩ := k
    simp only [QuotientGroup.mk_mul_of_mem _ e.1.2, QuotientGroup.out_eq']
  inj k a b e := by
    simp only [Prod.mk.injEq, mul_right_inj, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  surj b := by
    obtain ⟨g, j, o⟩ := b
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (X.A.stab (x j)) g
    refine ⟨(h⁻¹, o), ?_⟩
    simp [e]

variable {X x R s}

theorem indDec_emb (j : J) (c : G ⧸ X.A.stab (x j)) (h : X.A.stab (x j)) (o : (R j).Pos) :
    (indDec X x R).emb ⟨j, c⟩ (h, o) = (c.out * h, ⟨j, o⟩) := rfl

theorem ind_ι_d {n : ℕ} (hR : ∀ j, (R j).Res n) (k : IndK X x)
    (c : Ch (X.A.stab (x k.1) × (R k.1).Pos)) :
    (indC X x R s).d ((indDec X x R).ι k c) =
      (indDec X x R).ι k ((R k.1).co ((R k.1).d ((R k.1).unco c))) := by
  obtain ⟨j, q⟩ := k
  rw [← fext_d (hR j).good (hR j).free]
  let e : X.A.stab (x j) × (R j).Pos → G × IndI X x R := fun y => (q.out * y.1, ⟨j, y.2⟩)
  change (indC X x R s).d (push e c) = push e (fext (Act.free _ _) Pos.d c)
  refine mp_apply_ext (f := (indC X x R s).d ∘ₗ push e)
    (g := push e ∘ₗ fext (Act.free _ _) Pos.d) (fun ⟨h, o⟩ => ?_) c
  simp only [LinearMap.comp_apply, push_single, e, fext_bs]
  unfold Act.L
  rw [push_push, push_push]
  refine congrArg (fun F => push F o.d) (funext fun y => ?_)
  simp [Act.free, e, mul_assoc]

theorem sm_out (j : J) (g : G) : X.A.sm ((g : G ⧸ X.A.stab (x j)).out) (x j) = X.A.sm g (x j) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (X.A.stab (x j)) g
  rw [e, X.A.mul, (X.A.mem_stab).1 h.2]

theorem ind_ι_E (k : IndK X x) (c : Ch (X.A.stab (x k.1) × (R k.1).Pos)) :
    indE X x R ((indDec X x R).ι k c) = (R k.1).augc c • bs (X.A.sm k.2.out (x k.1)) := by
  have : indE X x R ∘ₗ (indDec X x R).ι k =
      LinearMap.toSpanSingleton ℤ _ (bs (X.A.sm k.2.out (x k.1))) ∘ₗ (R k.1).augc :=
    mp_ext fun ⟨h, o⟩ => by
      obtain ⟨j, q⟩ := k
      simp only [LinearMap.comp_apply, Dec.ι, push_single, indDec_emb, indE, fext_bs, augc,
        lin_single, one_smul, LinearMap.toSpanSingleton_apply, map_smul, Act.L_single, X.A.mul,
        (X.A.mem_stab).1 h.2]
  exact LinearMap.congr_fun this c

theorem co_d_d (hX : X.Good) (hF : X.Free) (c : Ch (G × X.Pos)) :
    X.co (X.d (X.unco (X.co (X.d (X.unco c))))) = 0 := by
  refine mp_apply_ext (f := X.co ∘ₗ X.d ∘ₗ X.unco ∘ₗ X.co ∘ₗ X.d ∘ₗ X.unco) (g := 0)
    (fun ⟨g, o⟩ => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hx : CheapRebuilding.Hm (fun x : G × X.Pos => x.2.deg) o.deg (bs (g, o)) := hm_bs _ _
  obtain ⟨r, hr⟩ : ∃ r, o.deg = r + 1 := ⟨o.deg - 1, by have := o.deg_pos; omega⟩
  rw [hr] at hx
  rcases r with _ | r
  · rw [co_d_one hX hx]; simp
  · rw [unco_co_d hX hF hx, hX.cx.sq, map_zero]

theorem augc_d (hX : X.Good) (hF : X.Free) (c : Ch (G × X.Pos)) :
    X.augc (X.co (X.d (X.unco c))) = 0 := by
  have : X.augc ∘ₗ X.co ∘ₗ X.d ∘ₗ X.unco = 0 := mp_ext fun ⟨g, o⟩ => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hx : CheapRebuilding.Hm (fun x : G × X.Pos => x.2.deg) o.deg (bs (g, o)) := hm_bs _ _
    obtain ⟨r, hr⟩ : ∃ r, o.deg = r + 1 := ⟨o.deg - 1, by have := o.deg_pos; omega⟩
    rw [hr] at hx
    rcases r with _ | _ | r
    · rw [co_d_one hX hx, map_zero]
    · rw [augc_eq hX (hm_co hX hF (hX.cx.hm (hm_unco hX hx))), unco_co_d hX hF hx, hX.cx.sq,
        map_zero]
    · exact augc_zero (hm_co hX hF (hX.cx.hm (hm_unco hX hx)))
  exact LinearMap.congr_fun this c

theorem hm_π {K : Type} {E : K → Type} (D : Dec B K E) {deg : B → ℕ} {dg : ∀ k, E k → ℕ}
    {r r' : ℕ} (k : K) (h : ∀ e, deg (D.emb k e) = r → dg k e = r') {c : Ch B}
    (hc : CheapRebuilding.Hm deg r c) : CheapRebuilding.Hm (dg k) r' (D.π k c) :=
  (supp_pull (D.inj k) hc).mono h

variable {n : ℕ} (hR : ∀ j, (R j).Res n)
include hR

theorem ind_good : (indC X x R s).Good := by
  refine fcx_good (fun ⟨j, o⟩ => ?_) (fun ⟨j, o⟩ => ?_)
  · have := o.deg_pos
    refine supp_push _ (hm_co (hR j).good (hR j).free (r := o.deg - 1) ?_) fun y hy => ?_
    · exact (hR j).good.cx.hm ((hm_bs _ o.rep).cast (by change o.deg = _; omega))
    · change y.2.deg + s - 1 + 1 = o.deg + s - 1
      have := y.2.deg_pos; change y.2.deg = _ at hy; omega
  · have : (indC X x R s).d ((indC X x R s).d (bs (1, ⟨j, o⟩))) = 0 := by
     rw [← (indDec X x R).total (bs (1, ⟨j, o⟩)), map_sum, map_sum]
     refine Finset.sum_eq_zero fun k _ => ?_
     rw [ind_ι_d hR, ind_ι_d hR, co_d_d (hR k.1).good (hR k.1).free, map_zero]
    simpa only [fext_one] using this

theorem ind_E_d (c : Ch (G × IndI X x R)) : indE X x R ((indC X x R s).d c) = 0 := by
  rw [← (indDec X x R).total c, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ind_ι_d hR, ind_ι_E, augc_d (hR k.1).good (hR k.1).free, zero_smul]

omit hR in
theorem ind_hm_ι {k : IndK X x} {r : ℕ} {c : Ch (X.A.stab (x k.1) × (R k.1).Pos)}
    (hc : CheapRebuilding.Hm (fun y => y.2.deg) (r + 1) c) :
    (indC X x R s).Hm (s + r) ((indDec X x R).ι k c) :=
  supp_push _ hc fun y hy => by change y.2.deg + s - 1 = _; change y.2.deg = _ at hy; omega

omit hR in
theorem ind_hm_π {k : IndK X x} {r : ℕ} {c : Ch (G × IndI X x R)}
    (hc : (indC X x R s).Hm (s + r) c) :
    CheapRebuilding.Hm (fun y => y.2.deg) (r + 1) ((indDec X x R).π k c) :=
  (supp_pull ((indDec X x R).inj k) hc).mono fun y hy => by
    have := y.2.deg_pos; change y.2.deg + s - 1 = _ at hy; change y.2.deg = _; omega

theorem ind_surj (hn : 0 < n) (j : J) (g : G) :
    ∃ c, (indC X x R s).Hm s c ∧ indE X x R c = bs (X.A.sm g (x j)) := by
  obtain ⟨c, hc, e⟩ := ex_co0 (hR j).good (hR j).free (hR j).aug ((hR j).ex 0 hn)
  let k : IndK X x := ⟨j, (g : G ⧸ X.A.stab (x j))⟩
  refine ⟨(indDec X x R).ι k c, Hm.cast (ind_hm_ι (s := s) (k := k) (r := 0) hc) (add_zero s), ?_⟩
  refine (ind_ι_E (R := R) k c).trans ?_
  change (R j).augc c • bs (X.A.sm (Quotient.out (g : G ⧸ X.A.stab (x j))) (x j)) = _
  rw [e, one_smul, sm_out]

theorem ind_ex (hx : ∀ j j' (g g' : G), X.A.sm g (x j) = X.A.sm g' (x j') → j = j')
    {r : ℕ} (hr : r + 1 < n) {z : Ch (G × IndI X x R)} (hz : (indC X x R s).Hm (s + r) z)
    (hd : (indC X x R s).d z = 0) (hE : indE X x R z = 0) :
    ∃ c, (indC X x R s).Hm (s + r + 1) c ∧ (indC X x R s).d c = z := by
  -- the augmentation vanishes on each piece
  have hinj : Function.Injective fun k : IndK X x => X.A.sm k.2.out (x k.1) := by
    rintro ⟨j, c⟩ ⟨j', c'⟩ e
    obtain rfl := hx j j' _ _ e
    congr 1
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq, Act.mem_stab,
      X.A.mul]
    change X.A.sm _ _ = X.A.sm _ _ at e
    rw [← e, X.A.sm_inv']
  have hE' : ∀ k, (R k.1).augc ((indDec X x R).π k z) = 0 := fun k => by
    have h2 : ∀ c, indE X x R c (X.A.sm k.2.out (x k.1)) = (R k.1).augc ((indDec X x R).π k c) :=
      (indDec X x R).ind _ (by simp) (fun c d hc hd => by simp [hc, hd]) fun k' c => by
        rw [ind_ι_E]
        by_cases hk : k' = k
        · subst hk; rw [Dec.π_ι]; simp
        · rw [Dec.π_ι_ne _ hk]; simp [hinj.ne hk]
    rw [← h2, hE]; rfl
  refine (indDec X x R).exists_fill z fun k => ?_
  obtain ⟨c, hc, e⟩ := ex_co (hR k.1).good (hR k.1).free (hR k.1).aug ((hR k.1).ex _ hr)
    (ind_hm_π hz) (by
      have := (indDec X x R).π_comm (d := (indC X x R s).d)
        (fun k => (R k.1).co ∘ₗ (R k.1).d ∘ₗ (R k.1).unco) (ind_ι_d hR) k z
      rw [hd, map_zero] at this; exact this.symm) (hE' k)
  exact ⟨c, ind_hm_ι hc, by rw [ind_ι_d hR, e]⟩

end ind
end Cx

end
end CheapRebuilding
