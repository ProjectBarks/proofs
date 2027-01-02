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

public import HomologyGrowth.CheapRebuilding.FP

@[expose] public section

/-!
# Subcomplexes and filtrations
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

namespace Cx
variable {X Y Z : Cx G}

/-! ### More on subcomplexes -/

/-- An invariant face-closed set of cells containing the augmentation. -/
structure SubC (X : Cx G) (p : X.B → Prop) : Prop where
  inv : ∀ g b, p b → p (X.A.sm g b)
  cl : ∀ b, p b → Supp p (X.d (bs b))
  zero : ∀ b, X.deg b = 0 → p b

theorem SubC.top (hX : X.Good) (n : ℕ) : SubC X fun b => X.deg b ≤ n :=
  ⟨fun g b h => by rwa [hX.inv], fun b hb => (hX.cx.sh b).mono fun _ h => by omega,
    fun b h => by omega⟩

theorem SubC.and {p q : X.B → Prop} (h : SubC X p) (h' : SubC X q) :
    SubC X fun b => p b ∧ q b :=
  ⟨fun g b hb => ⟨h.inv g b hb.1, h'.inv g b hb.2⟩,
    fun b hb => (h.cl b hb.1).and (h'.cl b hb.2), fun b hb => ⟨h.zero b hb, h'.zero b hb⟩⟩

namespace SubC
variable {p q : X.B → Prop} (hp : SubC X p) (hq : SubC X q)

abbrev cx : Cx G := X.sub p hp.inv

def inc : Mp hp.cx.B X.B := push Subtype.val
def prj : Mp X.B hp.cx.B := pull Subtype.val

theorem good (hX : X.Good) : hp.cx.Good := sub_good hp.cl hX
theorem aug (aX : X.Aug) : hp.cx.Aug := sub_aug aX hp.zero
theorem map (n : ℕ) : hp.cx.Map X n hp.inc := sub_map hp.cl n
theorem ov : Over hp.cx X hp.inc := over_push (X := hp.cx) _
theorem inc_d (c : Ch hp.cx.B) : hp.inc (hp.cx.d c) = X.d (hp.inc c) := sub_d hp.cl c
theorem prj_inc (c : Ch hp.cx.B) : hp.prj (hp.inc c) = c := pull_push Subtype.val_injective c
theorem inc_prj {c : Ch X.B} (h : Supp p c) : hp.inc (hp.prj c) = c := push_pull_eq (supp_val h)
theorem inj : Function.Injective hp.inc := push_inj Subtype.val_injective
theorem supp_inc (c : Ch hp.cx.B) : Supp p (hp.inc c) :=
  (supp_range _ c).mono fun _ ⟨b, e⟩ => e ▸ b.2
theorem hm_inc {r : ℕ} {c : Ch hp.cx.B} (h : hp.cx.Hm r c) : X.Hm r (hp.inc c) :=
  supp_push _ h fun _ h => h
theorem hm_prj {r : ℕ} {c : Ch X.B} (h : X.Hm r c) : hp.cx.Hm r (hp.prj c) :=
  supp_pull Subtype.val_injective h
theorem inc_L (g : G) (c : Ch hp.cx.B) : hp.inc (hp.cx.A.L g c) = X.A.L g (hp.inc c) :=
  (hp.map 0).eqv g c
theorem d_eq_zero {c : Ch hp.cx.B} (h : hp.cx.d c = 0) : X.d (hp.inc c) = 0 := by
  rw [← inc_d, h, map_zero]

theorem fill {r : ℕ} {c z : Ch X.B} (hc : X.Hm r c) (hpc : Supp p c) (e : X.d c = z) :
    hp.cx.Hm r (hp.prj c) ∧ hp.inc (hp.cx.d (hp.prj c)) = z :=
  ⟨hp.hm_prj hc, by rw [inc_d, hp.inc_prj hpc, e]⟩

theorem exAt {r : ℕ} (h : ∀ z, X.Hm r z → Supp p z → X.d z = 0 →
    ∃ c, X.Hm (r + 1) c ∧ Supp p c ∧ X.d c = z) : hp.cx.ExAt r := sub_exAt hp.cl h

theorem exAt' {n r : ℕ} (hle : ∀ b, X.deg b ≤ n → p b) (hr : r < n) (h : X.ExAt r) :
    hp.cx.ExAt r := hp.exAt fun z hz _ hd => by
  obtain ⟨c, hc, e⟩ := h z hz hd
  exact ⟨c, hc, Supp.mono hc fun b hb => hle b (by omega), e⟩

theorem stab_eq (b : hp.cx.B) : hp.cx.A.stab b = X.A.stab b.1 := by
  ext g; exact Subtype.ext_iff

/-- Corestriction of a map to a subcomplex. -/
theorem factor {n : ℕ} {f : Mp Y.B X.B} (hf : Y.Map X n f) (of : Over Y X f)
    (h : ∀ b, Supp p (f (bs b))) :
    Y.Map hp.cx n (hp.prj ∘ₗ f) ∧ Over Y hp.cx (hp.prj ∘ₗ f) ∧
      ∀ c, hp.inc ((hp.prj ∘ₗ f) c) = f c := by
  have e : ∀ c, hp.inc ((hp.prj ∘ₗ f) c) = f c := fun c =>
    hp.inc_prj (Supp.map (p := fun _ => True) (fun _ _ => trivial) f fun b _ => h b)
  refine ⟨⟨fun g c => hp.inj (by rw [e, inc_L, e, hf.eqv]),
    fun b => supp_pull Subtype.val_injective (hf.sh b),
    fun c hc => hp.inj (by rw [inc_d, e, e, hf.comm c hc])⟩, fun c hc => ?_, e⟩
  rw [← tot_push (Subtype.val : hp.cx.B → X.B)]; exact (congrArg tot (e c)).trans (of c hc)

theorem factor_sub (hpq : ∀ b, p b → q b) (n : ℕ) :
    hp.cx.Map hq.cx n (hq.prj ∘ₗ hp.inc) ∧ Over hp.cx hq.cx (hq.prj ∘ₗ hp.inc) ∧
      ∀ c, hq.inc ((hq.prj ∘ₗ hp.inc) c) = hp.inc c :=
  hq.factor (hp.map n) hp.ov fun _ => (hp.supp_inc _).mono hpq

theorem fin {J : Type} [Finite J] (e : J → X.B)
    (h : ∀ b, p b → ∃ j g, X.A.sm g (e j) = b) : hp.cx.Fin' := by
  refine Finite.of_surjective (β := hp.cx.A.Orb)
    (fun j : {j // p (e j)} => hp.cx.A.orb ⟨e j.1, j.2⟩) fun o => ?_
  obtain ⟨j, g, hg⟩ := h (hp.cx.A.out o).1 (hp.cx.A.out o).2
  have hj : p (e j) := by
    have := hp.inv g⁻¹ _ (hp.cx.A.out o).2
    rwa [← hg, X.A.sm_inv'] at this
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [← hp.cx.A.orb_out o]
  exact hp.cx.A.orb_eq.2 ⟨g, Subtype.ext hg⟩

end SubC

/-- Truncation of a resolution. -/
theorem Res.trunc {n m : ℕ} (h : X.Res n) (hm : m ≤ n) : ∃ Y : Cx G, Y.Res m :=
  have hp := SubC.top h.good m
  have : Finite X.A.Orb := h.fin
  ⟨hp.cx, hp.good h.good, fun b hb g e => h.free b.1 hb g (congrArg Subtype.val e), hp.aug h.aug,
    hp.fin X.A.out fun b _ => ⟨_, _, X.A.sm_tr b⟩, fun b => b.2,
    fun r hr => hp.exAt' (fun _ h => h) hr (h.ex r (by omega))⟩

/-- The image of a map out of a complex with finitely many orbits is controlled on
representatives. -/
theorem supp_of_reps (hX : X.Good) {f : Mp Y.B X.B} (hf : Eqv Y.A X.A f) {p : X.B → Prop}
    (hp : ∀ g b, p b → p (X.A.sm g b)) (h : ∀ o, Supp p (f (bs (Y.A.out o)))) (b : Y.B) :
    Supp p (f (bs b)) := by
  obtain ⟨o, g, rfl⟩ := exists_sm_out b
  rw [hf.bs]; exact supp_push _ (h o) (hp g)

theorem exists_common {ι : Type} [Finite ι] (P : ι → ℕ → Prop)
    (mono : ∀ i k l, k ≤ l → P i k → P i l) (h : ∀ i, ∃ k, P i k) : ∃ k, ∀ i, P i k := by
  have := Fintype.ofFinite ι
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun i => mono i _ _ (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩

theorem exists_supp_common {p : ℕ → B → Prop} (mono : ∀ k l, k ≤ l → ∀ b, p k b → p l b)
    {c : Ch B} (h : Supp (fun b => ∃ k, p k b) c) : ∃ k, Supp (p k) c := by
  obtain ⟨k, hk⟩ := exists_common (fun (b : c.support) k => p k b.1)
    (fun b k l hkl => mono k l hkl b) fun b => h.mem b.2
  exact ⟨k, fun b hb => hk ⟨b, Finsupp.mem_support_iff.2 hb⟩⟩

/-- Brown's criterion for an increasing filtration of subcomplexes. -/
theorem fp_of_filt (hX : X.Good) (aX : X.Aug) (p : ℕ → X.B → Prop) (hp : ∀ k, SubC X (p k))
    (mono : ∀ k l, k ≤ l → ∀ b, p k b → p l b) (exh : ∀ b, ∃ k, p k b)
    (fin : ∀ k n, ∃ S : Finset X.B, ∀ b, p k b → X.deg b ≤ n → ∃ s ∈ S, ∃ g, X.A.sm g s = b)
    (hst : ∀ b, X.deg b ≠ 0 → FP (X.A.stab b))
    (kill : ∀ k r, ∃ l, ∀ z, X.Hm r z → Supp (p k) z → X.d z = 0 →
      ∃ c, X.Hm (r + 1) c ∧ Supp (p l) c ∧ X.d c = z) : FP G := by
  intro n
  let V := fun k => (hp k).and (SubC.top hX n)
  have eX : X.Ex n := fun r _ z hz hd => by
    obtain ⟨k, hk⟩ := exists_supp_common mono (c := z) fun b _ => exh b
    obtain ⟨l, hl⟩ := kill k r
    obtain ⟨c, hc, -, e⟩ := hl z hz hk hd
    exact ⟨c, hc, e⟩
  refine fp_of_system X hX aX eX (fun k => (V k).cx) (fun k => (V k).good hX)
    (fun k => (V k).aug aX) (fun k => ?_) (fun k b hb => ?_) (fun C m f hm hC hf of => ?_)
    (fun k m hm => ?_)
  · obtain ⟨S, hS⟩ := fin k n
    exact (V k).fin (J := S) Subtype.val fun b hb => by
      obtain ⟨s, hs, g, e⟩ := hS b hb.1 hb.2; exact ⟨⟨s, hs⟩, g, e⟩
  · rw [(V k).stab_eq]; exact hst _ hb
  · have : Finite C.A.Orb := hC.fin
    obtain ⟨k, hk⟩ := exists_common (fun (o : C.A.Orb) k => Supp (p k) (f (bs (C.A.out o))))
      (fun o k l hkl h => h.mono (mono k l hkl)) fun o =>
        exists_supp_common mono fun b _ => exh b
    obtain ⟨h1, h2, -⟩ := (V k).factor hf of fun b =>
      (supp_of_reps hX hf.eqv (hp k).inv hk b).and ((hf.sh b).mono fun _ h => by
        have := hC.top b; omega)
    exact ⟨k, _, h1, h2⟩
  · obtain ⟨l, hl⟩ := kill k m
    have hle : ∀ b, p k b ∧ X.deg b ≤ n → p (max k l) b ∧ X.deg b ≤ n :=
      fun b hb => ⟨mono k _ (le_max_left _ _) b hb.1, hb.2⟩
    obtain ⟨h1, h2, h3⟩ := (V k).factor_sub (V (max k l)) hle m
    refine ⟨_, _, h1, h2, fun z hz hd => ?_⟩
    obtain ⟨c, hc, hpc, e⟩ := hl _ ((V k).hm_inc hz) (((V k).supp_inc z).mono fun _ h => h.1)
      ((V k).d_eq_zero hd)
    obtain ⟨a1, a2⟩ := (V (max k l)).fill hc
      ((hpc.mono (mono l _ (le_max_right _ _))).and (Supp.mono hc fun _ h => by omega)) e
    exact ⟨_, a1, (V _).inj (a2.trans (h3 z).symm)⟩

/-! ### Finite subcomplexes -/

/-- Every map out of a complex with finitely many orbits factors through a subcomplex with
finitely many orbits. -/
theorem exists_fin_sub (hX : X.Good) (aX : X.Aug) (finY : Y.Fin') {n : ℕ} {f : Mp Y.B X.B}
    (hf : Y.Map X n f) (of : Over Y X f) :
    ∃ (p : X.B → Prop) (hp : SubC X p), hp.cx.Fin' ∧
      Y.Map hp.cx n (hp.prj ∘ₗ f) ∧ Over Y hp.cx (hp.prj ∘ₗ f) := by
  have : Finite Y.A.Orb := finY
  have := Fintype.ofFinite Y.A.Orb
  -- closure under boundaries
  let step : Finset X.B → Finset X.B := fun S => S ∪ S.biUnion fun b => (X.d (bs b)).support
  let S0 : Finset X.B := Finset.univ.biUnion fun o => (f (bs (Y.A.out o))).support
  let S := step^[S0.sup X.deg] S0
  have grow : ∀ k, S0 ⊆ step^[k] S0 := fun k => by
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left
  have closed : ∀ k, ∀ b ∈ step^[k] S0, ∀ c ∈ (X.d (bs b)).support,
      c ∈ step^[k] S0 ∨ X.deg b + k ≤ S0.sup X.deg := fun k => by
    induction k with
    | zero => exact fun b hb _ _ => .inr (Finset.le_sup hb)
    | succ k ih =>
      intro b hb c hc
      rw [Function.iterate_succ_apply'] at hb ⊢
      rcases Finset.mem_union.1 hb with hb | hb
      · exact .inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, hc⟩))
      · obtain ⟨b', hb', hb⟩ := Finset.mem_biUnion.1 hb
        have := hX.cx.sh b' b (Finsupp.mem_support_iff.1 hb)
        rcases ih b' hb' b hb with h | h
        · exact .inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, h, hc⟩))
        · exact .inr (by omega)
  have hS : ∀ b ∈ S, Supp (· ∈ S) (X.d (bs b)) := fun b hb c hc => by
    have hc' := Finsupp.mem_support_iff.2 hc
    have := hX.cx.sh b c hc
    rcases closed _ b hb c hc' with h | h
    · exact h
    · omega
  let p : X.B → Prop := fun b => X.deg b = 0 ∨ ∃ s ∈ S, ∃ g, X.A.sm g s = b
  have hp : SubC X p := ⟨fun g b hb => hb.imp (fun h => (hX.inv g b).trans h)
      fun ⟨s, hs, g', e⟩ => ⟨s, hs, g * g', by rw [X.A.mul, e]⟩, fun b hb => by
    rcases hb with hb | ⟨s, hs, g, rfl⟩
    · rw [hX.cx.hm0 ((hm_bs _ b).cast hb)]; exact Supp.zero
    · rw [hX.eqv.bs]; exact supp_push _ (hS s hs) fun c hc => .inr ⟨c, hc, g, rfl⟩,
    fun _ h => .inl h⟩
  obtain ⟨b0, hb0⟩ := aX
  refine ⟨p, hp, hp.fin (J := Option S) (fun j => j.elim b0 Subtype.val) ?_, ?_⟩
  · rintro b (hb | ⟨s, hs, g, e⟩)
    · exact ⟨none, 1, (X.A.one _).trans (hb0.2 b hb).symm⟩
    · exact ⟨some ⟨s, hs⟩, g, e⟩
  · obtain ⟨h1, h2, -⟩ := hp.factor hf of (supp_of_reps hX hf.eqv hp.inv fun o c hc =>
      .inr ⟨c, grow _ (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _,
        Finsupp.mem_support_iff.2 hc⟩), 1, X.A.one _⟩)
    exact ⟨h1, h2⟩
end Cx

end
end CheapRebuilding
