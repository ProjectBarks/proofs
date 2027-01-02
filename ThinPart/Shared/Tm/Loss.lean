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

public import ThinPart.Shared.Tm.Dat

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open AddSubgroup

section abs
variable {G M X Y V ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y] [MulAction G V]
  [Fintype V] [Fintype ι] {a : Act G M} (E : Emb a ι)

theorem exists_lift_ten {Q : AddSubgroup (V → ℤ)} {q : (V → ℤ) →+ (Y → ℤ)} {v : Y → M}
    (hv : v ∈ ten (Q.map q) M) : ∃ w ∈ ten Q M, lmap q w = v :=
  ten_ind (fun v => ∃ w ∈ ten Q M, lmap q w = v) ⟨0, zero_mem _, map_zero _⟩
    (fun y hy m => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, pure_mem hz m, lmap_pure _ _ _⟩)
    (fun _ _ ⟨w, hw, e⟩ ⟨w', hw', e'⟩ => ⟨_, add_mem hw hw', by rw [map_add, e, e']⟩) hv

theorem ev_lmap (q : (V → ℤ) →+ (Y → ℤ)) (f : V → ι → G → ℤ) (i : ι) :
    ev G ι Y (lmap q f) i = q (ev G ι V f i) :=
  ctr_lmap q (AddMonoidHom.mk' (fun d : ι → G → ℤ => d i 1) fun _ _ => rfl) f

theorem exists_lift_up {Q : AddSubgroup (V → ℤ)} {q : (V → ℤ) →+ (Y → ℤ)} (hQ : Stb G Q)
    (hq : LHom G Q q) {d : Y → ι → G → ℤ} (hd : d ∈ up G ι (Q.map q)) :
    ∃ d' ∈ up G ι Q, lmap q d' = d := by
  choose z hz e using fun i => ev_mem hd.1 i
  refine ⟨_, ext1_mem hQ hz, ?_⟩
  rw [← ext1_ev (hq.tinv_mem (Z' := ⊤) (fun _ _ => trivial) _ (ext1_mem (ι := ι) hQ hz)).2,
    ← ext1_ev hd.2]
  congr 1; funext i; rw [ev_lmap, ev_ext1, e]

/-- **Loss bound through a correspondence.** -/
theorem h_le_h₁_corr {Q : AddSubgroup (V → ℤ)} {Z Z₁ : AddSubgroup (X → ℤ)}
    {p : (V → ℤ) →+ (X → ℤ)} {q : (V → ℤ) →+ (Y → ℤ)} (hQ : Stb G Q) (hp : LHom G Q p)
    (hq : LHom G Q q) (hZ : Q.map p = Z) (hle : Z₁ ≤ Z) {n : ℕ}
    (hn : IdxLe (E.nlo (Q.map q)) (up G ι (Q.map q)) n)
    (hk : ∀ z ∈ Q, q z = 0 → p z ∈ Z₁) : E.h Z ≤ E.h₁ Z Z₁ * n := by
  subst hZ
  have mp : ∀ z ∈ Q, p z ∈ Q.map p := fun z hz => ⟨z, hz, rfl⟩
  rw [Emb.h, Emb.h₁, ← relIndex_mul_relIndex (E.lo (Q.map p)) (up G ι Z₁ ⊔ E.lo (Q.map p)) _
    le_sup_right (sup_le (tinv_mono (fact G ι) hle) (E.lo_le _)), relIndex_sup_right]
  refine Nat.mul_le_mul_left _ (IdxLe.of_surj (S := up G ι Q)
    (T := (up G ι Z₁ ⊔ E.lo (Q.map p)).comap (lmap p)) (lmap p)
    (IdxLe.of_map (lmap q) hn (fun f hf => hq.tinv_mem (Z' := Q.map q) (fun z hz => ⟨z, hz, rfl⟩) _ hf)
      fun f hf e => ?_) (fun d hd => ?_) fun _ _ h => h).2
  · obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := e
    obtain ⟨w, hw, rfl⟩ := exists_lift_ten hv
    have g1 := nrm_mem_tinv a hQ hw
    have g3 := sub_mem hf (E.hom.tinv_mem g1)
    have g4 : lmap q (f - tmap E.j ((a.diag V).nrm ⊤ w)) = 0 := by
      rw [map_sub, lmap_tmap, hq.nrm a hw, e, sub_self]
    refine mem_sup.2 ⟨_, ⟨fun l => ?_, (hp.tinv_mem mp _ g3).2⟩, _,
      ⟨_, hp.tinv_mem mp a g1, rfl⟩, ?_⟩
    · rw [ctr_lmap]
      exact hk _ (g3.1 l) (by rw [← ctr_lmap, g4, map_zero])
    · rw [← lmap_tmap, ← map_add, sub_add_cancel]
  · obtain ⟨d', hd', rfl⟩ := exists_lift_up hQ hp hd
    exact ⟨d', hd', by rw [sub_self]; exact zero_mem _⟩

/-- Left and right projections on `X ⊕ Y`. -/
def pl : (X ⊕ Y → ℤ) →+ (X → ℤ) where
  toFun z x := z (.inl x)
  map_zero' := rfl
  map_add' _ _ := rfl

def pr : (X ⊕ Y → ℤ) →+ (Y → ℤ) where
  toFun z y := z (.inr y)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The graph of `φ` modulo `W₁`. -/
def grph (Z : AddSubgroup (X → ℤ)) (W W₁ : AddSubgroup (Y → ℤ)) (φ : (X → ℤ) →+ (Y → ℤ)) :
    AddSubgroup (X ⊕ Y → ℤ) where
  carrier := {z | pl z ∈ Z ∧ pr z ∈ W ∧ φ (pl z) - pr z ∈ W₁}
  add_mem' hx hy := ⟨by rw [map_add]; exact add_mem hx.1 hy.1,
    by rw [map_add]; exact add_mem hx.2.1 hy.2.1, by
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem hx.2.2 hy.2.2⟩
  zero_mem' := by simp
  neg_mem' hx := ⟨by rw [map_neg]; exact neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2.1, by
    rw [map_neg, map_neg, map_neg, neg_sub_neg, ← neg_sub]; exact neg_mem hx.2.2⟩

/-- **Loss bound for a map that is equivariant modulo `W₁`.** -/
theorem exists_loss {c : ℕ} (ha : Good a (Fintype.card ι) c) {Z Z₁ : AddSubgroup (X → ℤ)}
    {W W₁ : AddSubgroup (Y → ℤ)} {φ : (X → ℤ) →+ (Y → ℤ)} (hZ : Stb G Z) (hW : Stb G W)
    (hW₁ : Stb G W₁) (hφ : ∀ z ∈ Z, φ z ∈ W) (heq : ∀ g : G, ∀ z ∈ Z, φ (ga g z) - ga g (φ z) ∈ W₁)
    (hle : Z₁ ≤ Z) (hk : ∀ z ∈ Z, φ z ∈ W₁ → z ∈ Z₁) :
    ∃ W' ≤ W, Stb G W' ∧ E.h Z ≤ E.h₁ Z Z₁ *
      (Fintype.card G ^ (finrank ℤ W' * kloss G c) * E.h W') := by
  set Q := grph Z W W₁ φ
  have hQ : Stb G Q := fun g z ⟨h1, h2, h3⟩ => ⟨hZ g _ h1, hW g _ h2, by
    have := add_mem (heq g _ h1) (hW₁ g _ h3)
    rw [map_sub, sub_add_sub_cancel] at this
    exact this⟩
  have hq : LHom G Q pr := fun _ _ _ => rfl
  have hs := hq.stb_map hQ
  refine ⟨_, ?_, hs, h_le_h₁_corr E (p := pl) hQ (fun _ _ _ => rfl) hq ?_ hle (E.nlo_idx ha hs)
    fun z ⟨h1, _, h3⟩ e => hk _ h1 (by rwa [e, sub_zero] at h3)⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hz.2.1
  · refine le_antisymm ?_ fun z hz => ⟨Sum.elim z (φ z), ⟨hz, hφ z hz, ?_⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hz.1
    · change φ z - φ z ∈ W₁
      rw [sub_self]; exact zero_mem _

end abs


section dat
open Shared.Torus Matrix
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {M ι : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [Fintype ι]
  {a : Act (L ≃ₐ[k] L) M} (E : Emb a ι) (T : Datum k L)

/-- The ambient coordinates of the auxiliary lattice. -/
abbrev Jx : Type := Σ _ : Fin T.q, L ≃ₐ[k] L

/-- The coinduced embedding of the auxiliary lattice. -/
def coind : (Fin T.q → ℤ) →+ (Jx T → ℤ) :=
  AddMonoidHom.mk' (fun w p => (T.σ p.2⁻¹ *ᵥ w) p.1) fun _ _ => funext fun p => by
    rw [mulVec_add]; rfl

variable {T}

theorem coind_one (w : Fin T.q → ℤ) (j : Fin T.q) : coind T w ⟨j, 1⟩ = w j := by
  change (T.σ (1 : L ≃ₐ[k] L)⁻¹ *ᵥ w) j = _
  rw [inv_one, map_one, one_mulVec]

theorem coind_smul (g : L ≃ₐ[k] L) (w : Fin T.q → ℤ) : coind T (T.σ g *ᵥ w) = ga g (coind T w) :=
  funext fun p => by
    change (T.σ p.2⁻¹ *ᵥ T.σ g *ᵥ w) p.1 = (T.σ (g⁻¹ * p.2)⁻¹ *ᵥ w) p.1
    rw [mulVec_mulVec, ← map_mul, _root_.mul_inv_rev, inv_inv]

theorem coind_inj : Function.Injective (coind T) := fun w w' h =>
  funext fun j => by rw [← coind_one w j, h, coind_one]

theorem stb_coind : Stb (L ≃ₐ[k] L) (coind T).range := by
  rintro g _ ⟨w, rfl⟩; exact ⟨_, coind_smul g w⟩

theorem rk_coind_le {W : AddSubgroup (Jx T → ℤ)} (h : W ≤ (coind T).range) :
    rk W ≤ T.q := by
  refine (rk_le h).trans_eq ?_
  rw [AddMonoidHom.range_eq_map, rk_map _ fun x _ e => coind_inj (e.trans (map_zero _).symm),
    rk, AddSubgroup.topEquiv.toIntLinearEquiv.finrank_eq, finrank_fin_fun]

theorem coind_mem_scl {w : Fin T.q → ℤ} : coind T w ∈ scl T.e (coind T).range ↔ w ∈ dvdE T.e := by
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, e⟩ j
    rw [← coind_inj (show coind T (T.e • v) = coind T w from (map_nsmul _ _ _).trans e)]
    exact ⟨v j, rfl⟩
  · intro h
    choose v hv using h
    exact ⟨_, ⟨v, rfl⟩, (map_nsmul (coind T) T.e v).symm.trans
      (congrArg _ (funext fun j => (hv j).symm))⟩

/-- **Loss bound for a datum.** -/
theorem exists_loss_dat {c n : ℕ} (ha : Good a (Fintype.card ι) c) (hT : T.Valid n) :
    ∃ W : AddSubgroup (Jx T → ℤ), Stb (L ≃ₐ[k] L) W ∧ rk W ≤ T.q ∧
      E.h (lat T) ≤ E.h₁ (lat T) (lat₁ T) *
        (Fintype.card (L ≃ₐ[k] L) ^ (finrank ℤ W * kloss (L ≃ₐ[k] L) c) * E.h W) := by
  obtain ⟨W, hW, hs, h⟩ := exists_loss E ha (φ := (coind T).comp (phi T)) (stb_lat hT) stb_coind
    (stable_scl stb_coind T.e) (fun z _ => ⟨phi T z, rfl⟩) (fun g z hz => by
      change coind T (T.Φ *ᵥ ga (X := Ix T) g z) - ga g (coind T (T.Φ *ᵥ z)) ∈ _
      rw [← coind_smul, ← map_sub, coind_mem_scl, ga_ix]
      exact hT.equivar g z hz) lat₁_le fun z hz h => ⟨hz, coind_mem_scl.1 h⟩
  exact ⟨W, hs, rk_coind_le hW, h⟩

end dat

end

end Shared.Tm
