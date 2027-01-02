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

public import HomologyGrowth.CheapRebuilding.HCore
public import HomologyGrowth.CheapRebuilding.Cheap

@[expose] public section

/-!
# Coinvariants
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
open Cx Shared
variable {B C Q Q' Q'' : Type} {G H : Type} [Group G] [Group H]

/-- A model of the coinvariants of the positive part of `X`. -/
structure Coinv (X : Cx H) (Q : Type) where
  q : Mp X.B Q
  s : Q → X.B
  deg : Q → ℕ
  d : Mp Q Q
  cx : IsCx deg d
  sdeg : ∀ x, X.deg (s x) = deg x
  pos : ∀ x, deg x ≠ 0
  qs : ∀ x, q (bs (s x)) = bs x
  inv : ∀ g b, q (bs (X.A.sm g b)) = q (bs b)
  surj : ∀ b, X.deg b ≠ 0 → ∃ x g, X.A.sm g (s x) = b
  zero : ∀ b, X.deg b = 0 → q (bs b) = 0
  comm : ∀ x, d (bs x) = q (X.d (bs (s x)))

namespace Coinv
variable {X Y Z : Cx H} (P : Coinv X Q) (P' : Coinv Y Q') (P'' : Coinv Z Q'')

theorem q_L (g : H) (c : Ch X.B) : P.q (X.A.L g c) = P.q c :=
  mp_apply_ext (f := P.q ∘ₗ X.A.L g) (fun b => by simpa using P.inv g b) c

theorem q_s (c : Ch Q) : P.q (push P.s c) = c :=
  mp_apply_ext (f := P.q ∘ₗ push P.s) (g := LinearMap.id) (fun x => by simpa using P.qs x) c

theorem q_zero {c : Ch X.B} (hc : X.Hm 0 c) : P.q c = 0 := hc.congr P.q 0 P.zero

theorem sh_s : Sh P.deg X.deg 0 0 (push P.s) := sh_push _ fun x => by rw [P.sdeg]

theorem sh_q (hX : X.Good) : Sh X.deg P.deg 0 0 P.q := fun b => by
  by_cases hb : X.deg b = 0
  · rw [P.zero b hb]; exact Supp.zero
  · obtain ⟨x, g, rfl⟩ := P.surj b hb
    rw [P.inv, P.qs, hX.inv, P.sdeg]
    exact Supp.single (p := fun c => P.deg c + 0 = P.deg x + 0) rfl 1

/-- Descent of a map. -/
def desc (f : Mp X.B Y.B) : Mp Q Q' := P'.q ∘ₗ f ∘ₗ push P.s

theorem desc_apply (f : Mp X.B Y.B) (c : Ch Q) : P.desc P' f c = P'.q (f (push P.s c)) := rfl

/-- `f` descends. -/
def Dsc (f : Mp X.B Y.B) : Prop := Eqv X.A Y.A f ∧ ∀ b, X.deg b = 0 → P'.q (f (bs b)) = 0

theorem desc_q {f : Mp X.B Y.B} (hf : P'.Dsc f) (c : Ch X.B) :
    P.desc P' f (P.q c) = P'.q (f c) :=
  mp_apply_ext (f := P.desc P' f ∘ₗ P.q) (g := P'.q ∘ₗ f) (fun b => by
    simp only [LinearMap.comp_apply, desc_apply]
    by_cases hb : X.deg b = 0
    · rw [P.zero b hb, hf.2 b hb]; simp
    · obtain ⟨x, g, rfl⟩ := P.surj b hb
      rw [P.inv, P.qs, push_single, hf.1.bs, P'.q_L]) c

theorem dsc_d (hX : X.Good) : P.Dsc X.d :=
  ⟨hX.eqv, fun b hb => by rw [hX.cx.hm0 ((hm_bs _ b).cast hb), map_zero]⟩

theorem d_eq : P.d = P.desc P X.d := mp_ext fun x => by rw [P.comm, desc_apply, push_single]

theorem d_q (hX : X.Good) (c : Ch X.B) : P.d (P.q c) = P.q (X.d c) := by
  rw [P.d_eq, P.desc_q P (P.dsc_d hX)]

theorem dsc_map {n : ℕ} {f : Mp X.B Y.B} (hf : X.Map Y n f) : P'.Dsc f :=
  ⟨hf.eqv, fun b hb => P'.q_zero (hf.sh.hm ((hm_bs _ b).cast hb))⟩

theorem sh_desc (hY : Y.Good) {s t : ℕ} {f : Mp X.B Y.B} (hf : Sh X.deg Y.deg s t f) :
    Sh P.deg P'.deg s t (P.desc P' f) := ((P'.sh_q hY).comp (hf.comp P.sh_s)).congr (by omega)

theorem desc_comm (hX : X.Good) (hY : Y.Good) {n r : ℕ} {f : Mp X.B Y.B} (hf : X.Map Y n f)
    (hr : r ≤ n) {c : Ch Q} (hc : Hm P.deg r c) :
    P'.d (P.desc P' f c) = P.desc P' f (P.d c) := by
  rw [desc_apply, P'.d_q hY, hf.comm_hm (P.sh_s.hm hc) hr, ← P.desc_q P' (P'.dsc_map hf),
    ← P.d_q hX, P.q_s]

/-- Comparison of resolutions on coinvariants. -/
theorem exists_hret (hX : X.Good) (fX : X.Free) (aX : X.Aug) (hY : Y.Good) (fY : Y.Free)
    (aY : Y.Aug) {r : ℕ} (eX : X.Ex (r + 1)) (eY : Y.Ex (r + 1)) :
    ∃ f g h, HRet P.deg P.d P'.deg P'.d r f g h := by
  obtain ⟨f, hf, of⟩ := exists_cmp hX hY fX aX aY eY
  obtain ⟨g, hg, og⟩ := exists_cmp hY hX fY aY aX eX
  obtain ⟨h, eh, sh, h0, hh⟩ := exists_htpy' hX hX fX aX eX (map_id _) ((hg.comp hf).mono (Nat.sub_le _ _)) over_id
    (og.comp of hf)
  have dh : P.Dsc h := ⟨eh, fun b hb => by rw [h0 _ ((hm_bs _ b).cast hb), map_zero]⟩
  refine ⟨P.desc P' f, P'.desc P g, P.desc P h, P.cx, P.sh_desc P' hY hf.sh,
    fun c hc => P.desc_comm P' hX hY hf (by omega) hc,
    fun c hc => P.desc_comm P' hX hY hf le_rfl hc,
    fun c hc => P'.desc_comm P hY hX hg le_rfl hc, fun c hc => ?_⟩
  have := congrArg P.q (hh _ ((P.sh_s.hm hc).low (Nat.lt_succ_self r)))
  simp only [map_add, map_sub, LinearMap.comp_apply, LinearMap.id_apply, P.q_s] at this
  have e : P.d c = P.q (X.d (push P.s c)) := by rw [← P.d_q hX, P.q_s]
  rw [desc_apply, P.d_q hX, e, P.desc_q P dh, P.desc_apply P' f, P'.desc_q P (P.dsc_map hg), this]

end Coinv

/-! ### Coinvariants of a restricted resolution -/

/-- The coinvariants of `X` under `Λ`, identified with the evaluation on `G ⧸ Λ`. -/
def coinvSub {X : Cx G} (hX : X.Good) (fX : X.Free) (Λ : Subgroup G) :
    Coinv (X.res Λ.subtype) ((G ⧸ Λ) × X.Pos) where
  q := ev (Act.of G (G ⧸ Λ)) ((1 : G) : G ⧸ Λ) ∘ₗ X.co
  s x := Pos.cell (X := X) (x.1.out⁻¹, x.2)
  deg := dg Pos.deg
  d := evM (Act.of G (G ⧸ Λ)) X.dF
  cx := (fc hX fX).ev _
  sdeg x := Pos.cell_deg hX (_, _)
  pos x := x.2.2
  qs := by
    rintro ⟨ω, o⟩
    change ev _ _ (X.co (bs (Pos.cell (X := X) (ω.out⁻¹, o)))) = _
    rw [co_cell fX, ev_bs]
    simp [Act.of]
  inv g b := by
    change ev _ _ (X.co (bs (X.A.sm g b))) = ev _ _ (X.co (bs b))
    rw [(co_eqv hX fX).bs, ev_L]
    congr 2
    change (((g : G)⁻¹ * 1 : G) : G ⧸ Λ) = ((1 : G) : G ⧸ Λ)
    rw [QuotientGroup.eq]; simp
  surj b hb := by
    obtain ⟨⟨g, o⟩, rfl⟩ := Pos.exists_cell hX (b := b) hb
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul Λ g⁻¹
    refine ⟨(((g⁻¹ : G) : G ⧸ Λ), o), k, ?_⟩
    change X.A.sm k (Pos.cell (((g⁻¹ : G) : G ⧸ Λ).out⁻¹, o)) = _
    rw [← Pos.cell_sm (X := X), e]
    simp [Act.free]
  zero b hb := by
    change ev _ _ (X.co (bs b)) = 0
    rw [co_zero hX ((hm_bs _ b).cast hb), map_zero]
  comm := by
    rintro ⟨ω, o⟩
    have e : ((ω, o) : (G ⧸ Λ) × X.Pos) =
        ((Act.of G (G ⧸ Λ)).sm (ω.out⁻¹)⁻¹ ((1 : G) : G ⧸ Λ), o) := by simp [Act.of]
    change _ = ev _ _ (X.co (X.d (bs (Pos.cell (X := X) (ω.out⁻¹, o)))))
    conv_lhs => rw [e, ← ev_bs, evM_ev _ (fc hX fX).eqv, dF_eq hX fX]
    rw [unco, push_single]

end
end CheapRebuilding
