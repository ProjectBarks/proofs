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

public import HomologyGrowth.CheapRebuilding.Eval

@[expose] public section

/-!
# Cheapness of free complexes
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
variable {B C I J Ω : Type} {G : Type} [Group G]

namespace Cx
variable {X Y Z : Cx G}

variable (X) in
/-- The differential in coordinates. -/
def dF : Mp (G × X.Pos) (G × X.Pos) := fext (Act.free G X.Pos) Pos.d

variable (X) in
/-- `X` is cheap in augmented degrees `< K`. -/
def Cheap (K : ℕ) : Prop := CheapF Pos.deg X.dF K

theorem dF_eq (hX : X.Good) (hF : X.Free) (c : Ch (G × X.Pos)) :
    X.dF c = X.co (X.d (X.unco c)) := fext_d hX hF c

theorem sh_unco (hX : X.Good) : Sh (dg Pos.deg) X.deg 0 0 X.unco :=
  sh_push _ fun x => by rw [Pos.cell_deg hX]

theorem sh_co (hX : X.Good) (hF : X.Free) : Sh X.deg (dg Pos.deg) 0 0 X.co := fun b =>
  (supp_pull (Pos.cell_inj hF) (hm_bs X.deg b)).mono fun x h => by
    change x.2.deg + 0 = _; rw [← Pos.cell_deg hX, h]

theorem fc (hX : X.Good) (hF : X.Free) : FC G X.Pos Pos.deg X.dF :=
  ⟨fext_eqv _ _, ⟨fun x => by
    rw [dF_eq hX hF]
    exact ((sh_co hX hF).comp (hX.cx.sh.comp (sh_unco hX))) x, fun c => by
    rw [dF_eq hX hF, dF_eq hX hF, co_d_d hX hF]⟩⟩

/-- A map in coordinates. -/
def mF (X Y : Cx G) (f : Mp X.B Y.B) : Mp (G × X.Pos) (G × Y.Pos) := Y.co ∘ₗ f ∘ₗ X.unco

theorem mF_apply (f : Mp X.B Y.B) (c : Ch (G × X.Pos)) : mF X Y f c = Y.co (f (X.unco c)) := rfl

theorem mF_eqv (hY : Y.Good) (fY : Y.Free) {f : Mp X.B Y.B} (hf : Eqv X.A Y.A f) :
    Eqv (Act.free G X.Pos) (Act.free G Y.Pos) (mF X Y f) :=
  (co_eqv hY fY).comp (hf.comp unco_eqv)

theorem unco_co_map (hX : X.Good) (hY : Y.Good) {f : Mp X.B Y.B} (hf : Sh X.deg Y.deg 0 0 f)
    (c : Ch (G × X.Pos)) : Y.unco (Y.co (f (X.unco c))) = f (X.unco c) :=
  unco_co hY ((supp_unco hX c).map f fun b hb => (hf b).mono fun _ h => by omega)

theorem unco_co_dF (hX : X.Good) (hF : X.Free) {f : Mp X.B Y.B} (hY : Y.Good) (fY : Y.Free)
    (hf : Sh X.deg Y.deg 0 0 f) (c : Ch (G × X.Pos)) :
    Y.co (f (X.unco (X.co (X.d (X.unco c))))) = Y.co (f (X.d (X.unco c))) := by
  have : Y.co ∘ₗ f ∘ₗ X.unco ∘ₗ X.co = Y.co ∘ₗ f := mp_ext fun b => by
    simp only [LinearMap.comp_apply]
    by_cases hb : X.deg b = 0
    · have h0 := (hm_bs X.deg b).cast hb
      rw [co_zero hX h0, co_zero hY (hf.hm h0)]; simp
    · rw [unco_co hX (Supp.single (p := fun b => X.deg b ≠ 0) hb 1)]
  exact LinearMap.congr_fun this _

theorem low_unco (hX : X.Good) {k : ℕ} {c : Ch (G × X.Pos)} (hc : Low (dg Pos.deg) k c) :
    Low X.deg k (X.unco c) := (sh_unco hX).filt.low hc fun _ _ => by omega

theorem Map.cmap (hX : X.Good) (fX : X.Free) (hY : Y.Good) (fY : Y.Free) {n k : ℕ}
    {f : Mp X.B Y.B} (hf : X.Map Y n f) (hk : k ≤ n + 1) :
    CMap (dg Pos.deg) X.dF (dg Pos.deg) Y.dF k (mF X Y f) :=
  ⟨((sh_co hY fY).comp (hf.sh.comp (sh_unco hX))).filt, fun c hc => by
    rw [dF_eq hY fY, dF_eq hX fX, mF_apply, mF_apply, unco_co_map hX hY hf.sh,
      unco_co_dF hX fX hY fY hf.sh, hf.comm _ (low_unco hX (hc.mono hk))]⟩

/-- The homotopy identity passes to coordinates. -/
theorem htpy_F (hX : X.Good) (fX : X.Free) (hY : Y.Good) {K : ℕ} {f : Mp X.B Y.B}
    {g : Mp Y.B X.B} {h : Mp X.B X.B} (sf : Sh X.deg Y.deg 0 0 f) (sh : Sh X.deg X.deg 1 0 h)
    (h0 : ∀ c, X.Hm 0 c → h c = 0)
    (hh : ∀ c, Low X.deg K c → X.d (h c) + h (X.d c) = c - g (f c)) {c : Ch (G × X.Pos)}
    (hc : Low (dg Pos.deg) K c) :
    X.dF (mF X X h c) + mF X X h (X.dF c) = c - mF Y X g (mF X Y f c) := by
  refine hc.congr (X.dF ∘ₗ mF X X h + mF X X h ∘ₗ X.dF)
    (LinearMap.id - mF Y X g ∘ₗ mF X Y f) fun x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
  have e1 : X.unco (X.co (h (X.unco (bs x)))) = h (X.unco (bs x)) := unco_co hX
    (Supp.map (p := fun _ => True) (fun _ _ => trivial) h fun b _ => (sh b).mono fun _ h => by
      omega)
  have := congrArg X.co (hh _ (low_unco hX (low_bs hx)))
  rw [map_add, map_sub, co_unco fX] at this
  rw [dF_eq hX fX, dF_eq hX fX, mF_apply, mF_apply, mF_apply, mF_apply, e1,
    unco_co_map hX hY sf]
  obtain ⟨r, hr⟩ : ∃ r, x.2.deg = r + 1 := ⟨x.2.deg - 1, by have := x.2.deg_pos; omega⟩
  have hxm : CheapRebuilding.Hm (fun x : G × X.Pos => x.2.deg) (r + 1) (bs x) := (hm_bs _ x).cast hr
  rcases r with _ | r
  · have hd0 := hX.cx.hm (hm_unco hX hxm)
    rw [co_d_one hX hxm, map_zero, map_zero, map_zero, ← this, h0 _ hd0, map_zero]
  · rw [unco_co_d hX fX hxm, this]

/-- **Splicing.** -/
theorem Cheap.transfer (hX : X.Good) (fX : X.Free) (nX : X.Fin') (hY : Y.Good) (fY : Y.Free)
    (nY : Y.Fin') {K n n' : ℕ} {f : Mp X.B Y.B} {g : Mp Y.B X.B} {h : Mp X.B X.B}
    (hf : X.Map Y n f) (hn : K ≤ n + 1) (hg : Y.Map X n' g) (hn' : K ≤ n')
    (eh : Eqv X.A X.A h) (sh : Sh X.deg X.deg 1 0 h) (h0 : ∀ c, X.Hm 0 c → h c = 0)
    (hh : ∀ c, Low X.deg K c → X.d (h c) + h (X.d c) = c - g (f c)) (H : Y.Cheap K) :
    X.Cheap K := by
  have : Finite X.A.Orb := nX
  have : Finite Y.A.Orb := nY
  exact CheapF.transfer (fc hX fX) (fc hY fY) (mF_eqv hY fY hf.eqv) (mF_eqv hX fX hg.eqv)
    (mF_eqv hX fX eh) (hf.cmap hX fX hY fY hn) (hg.cmap hY fY hX fX (by omega))
    (fun c hc => htpy_F hX fX hY hf.sh sh h0 hh hc)
    ((sh_co hX fX).comp (sh.comp (sh_unco hX))).filt H

/-- Transfer between resolutions. -/
theorem Cheap.of_res {K n n' : ℕ} (hX : X.Res n) (hY : Y.Res n') (hn : K ≤ n) (hn' : K ≤ n' + 1)
    (H : Y.Cheap K) : X.Cheap K := by
  obtain ⟨f, hf, of⟩ := exists_cmp hX.good hY.good hX.free hX.aug hY.aug (n := K - 1)
    fun r hr => hY.ex r (by omega)
  obtain ⟨g, hg, og⟩ := exists_cmp hY.good hX.good hY.free hY.aug hX.aug (n := K)
    fun r hr => hX.ex r (by omega)
  have hgf := (hg.mono (Nat.sub_le K 1)).comp hf
  obtain ⟨h, eh, sh, h0, hh⟩ := exists_htpy' hX.good hX.good hX.free hX.aug (n := K)
    (fun r hr => hX.ex r (by omega)) (map_id (K - 1)) hgf over_id (og.comp of hf)
  exact H.transfer hX.good hX.free hX.fin hY.good hY.free hY.fin hf (by omega) hg le_rfl eh sh
    h0 hh

/-! ### Presentations -/

/-- Cheapness may be checked in any free presentation `e` of the positive cells of `X`. -/
theorem Cheap.of_pres [Finite I] (hX : X.Good) (fX : X.Free) (nX : X.Fin') {K : ℕ}
    {deg : I → ℕ} {d : Mp (G × I) (G × I)} (hI : FC G I deg d) (e : G × I → X.B)
    (inj : Function.Injective e) (ee : ∀ g x, e ((Act.free G I).sm g x) = X.A.sm g (e x))
    (hdeg : ∀ x, X.deg (e x) = deg x.2) (hpos : ∀ i, deg i ≠ 0)
    (surj : ∀ b, X.deg b ≠ 0 → ∃ x, e x = b)
    (hd : ∀ x, X.co (push e (d (bs x))) = X.co (X.d (bs (e x)))) (H : CheapF deg d K) :
    X.Cheap K := by
  have : Finite X.A.Orb := nX
  have e1 : Eqv (Act.free G I) X.A (push e) := eqv_push e ee
  have back : ∀ c, Supp (fun b => X.deg b ≠ 0) c → push e (pull e c) = c := fun c hc =>
    push_pull_eq (hc.mono surj)
  have z : ∀ c, X.Hm 0 c → pull e c = 0 := fun c hc => hc.congr (pull e) 0 fun b hb =>
    pull_out fun ⟨x, h⟩ => hpos x.2 (by rw [← hdeg, h, hb])
  have e2 : Eqv X.A (Act.free G I) (pull e) := eqv_of fun g b => by
    by_cases hb : X.deg b = 0
    · rw [z _ ((hm_bs _ b).cast hb), z _ ((hm_bs _ _).cast ((hX.inv g b).trans hb)), map_zero]
    · obtain ⟨x, rfl⟩ := surj b hb
      rw [← ee, pull_bs inj, pull_bs inj, Act.L_single]
  have s1 : Sh (dg deg) X.deg 0 0 (push e) := sh_push _ fun x => by rw [hdeg]
  have s2 : Sh X.deg (dg deg) 0 0 (pull e) := fun b =>
    (supp_pull inj (hm_bs X.deg b)).mono fun x h => by change deg x.2 + 0 = _; rw [← hdeg, h]
  have pos : ∀ c, Supp (fun b => X.deg b ≠ 0) (push e c) := fun c =>
    supp_push (p := fun _ => True) _ (fun _ _ => trivial) fun x _ => by rw [hdeg]; exact hpos _
  have hd' : ∀ c, X.co (push e (d c)) = X.co (X.d (push e c)) :=
    mp_apply_ext (f := X.co ∘ₗ push e ∘ₗ d) (g := X.co ∘ₗ X.d ∘ₗ push e) fun x => by
      simpa using hd x
  have pc : ∀ c, pull e (X.unco (X.co c)) = pull e c :=
    mp_apply_ext (f := pull e ∘ₗ X.unco ∘ₗ X.co) fun b => by
      simp only [LinearMap.comp_apply]
      by_cases hb : X.deg b = 0
      · have h0 := (hm_bs X.deg b).cast hb
        rw [co_zero hX h0, z _ h0]; simp
      · rw [unco_co hX (Supp.single (p := fun b => X.deg b ≠ 0) hb 1)]
  have g1 : ∀ c, X.co (push e (d c)) = X.dF (X.co (push e c)) := fun c => by
    rw [dF_eq hX fX, unco_co hX (pos c), hd']
  refine CheapF.iso (fc hX fX) hI (pull e ∘ₗ X.unco) (X.co ∘ₗ push e) (e2.comp unco_eqv)
    ((co_eqv hX fX).comp e1) ⟨(s2.comp (sh_unco hX)).filt, fun c _ => push_inj inj ?_⟩
    ⟨((sh_co hX fX).comp s1).filt, fun c _ => (g1 c).symm⟩ (fun c => ?_) H
  · simp only [LinearMap.comp_apply]
    rw [dF_eq hX fX, pc]
    have : push e (d (pull e (X.unco c))) = X.unco (X.co (push e (d (pull e (X.unco c))))) :=
      (unco_co hX (pos _)).symm
    rw [this, hd', back _ (supp_unco hX c), ← pc (X.d _), back _ (supp_unco hX _)]
  · simp only [LinearMap.comp_apply]; rw [back _ (supp_unco hX c), co_unco fX]

end Cx

end
end CheapRebuilding
