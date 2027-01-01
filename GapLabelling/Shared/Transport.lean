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

public import GapLabelling.Shared.Net

@[expose] public section

section
/-!
# The Euler characteristic of a net by mass transport
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.openClassical false

/-- Indicator of a predicate with value `c`. -/
def ind (P : Pl → Prop) (c : ℝ) (p : Pl) : ℝ := open Classical in if P p then c else 0

lemma ind_pos {P : Pl → Prop} {c : ℝ} {p : Pl} (h : P p) : ind P c p = c := if_pos h
lemma ind_neg {P : Pl → Prop} {c : ℝ} {p : Pl} (h : ¬ P p) : ind P c p = 0 := if_neg h

lemma loc_ind {P : Pl → Prop} (hP : Loc P) (c : ℝ) : Loc (ind P c) :=
  hP.map fun a => open Classical in if a then c else 0

lemma bdd_ind {P : Pl → Prop} (hP : Bdd P) (c : ℝ) : Bdd fun p => ind P c p ≠ 0 :=
  hP.mono fun p hp => by by_contra h; exact hp (ind_neg h)

lemma area_eq_ind (P : Pl → Prop) (c : ℝ) : ∫ p, ind P c p = c * area P := by
  rw [area, ← integral_const_mul]
  congr 1; funext p
  by_cases h : P p
  · rw [ind_pos h, indicator_of_mem (show p ∈ {p | P p} from h), mul_one]
  · rw [ind_neg h, indicator_of_notMem (show p ∉ {p | P p} from h), mul_zero]

lemma LocOn.pi {α ι : Type*} [Finite ι] {P : Pl → Prop} {F : ι → Pl → α}
    (h : ∀ i, LocOn P (F i)) : LocOn P fun p i => F i p := by
  classical
  have := Fintype.ofFinite ι
  choose L hL using h
  exact ⟨Finset.univ.biUnion L, fun p q hp hq e => funext fun i =>
    hL i p q hp hq (e.mono (Finset.subset_biUnion_of_mem L (Finset.mem_univ i)))⟩

namespace Net
variable {D : Type} [Fintype D] [DecidableEq D] (X : Net D)

lemma L_iff (p : Pl) (d : D × Lam) : X.L p d ↔ X.L (p - proj d.2) (d.1, 0) := by
  have := X.L_mv d.2 (p - proj d.2) (d.1, 0)
  simpa [mvD] using this

lemma loc_tw' (d : D × Lam) : LocOn (fun p => X.L p d) fun p => X.tw p d := by
  refine (((X.loc_tw d.1).translate d.2).map (mvD d.2)).mono (fun p hp => (X.L_iff p d).1 hp)
    |>.congr fun p hp => ?_
  have := X.tw_mv d.2 (p - proj d.2) (d.1, 0) ((X.L_iff p d).1 hp)
  have e : mvD d.2 (d.1, (0 : Lam)) = d := by simp [mvD]
  rw [sub_add_cancel, e] at this
  exact this.symm

lemma loc_iter (a : D) (i : ℕ) :
    LocOn (fun p => X.L p (a, 0)) fun p => (X.rot p)^[i] (a, 0) := by
  induction i with
  | zero => exact LocOn.const _
  | succ i ih =>
    refine ((ih.bind' (X.loc_L a) (F := fun d p => X.rot p d) fun d =>
      ((X.loc_tw' d).map X.nx).mono ?_)).congr fun p _ => (iterate_succ_apply' _ _ _).symm
    rintro p ⟨hp, rfl⟩; exact X.iter_L hp i

/-- The vertex cycle of `(a, 0)`. -/
def O (a : D) (p : Pl) : Finset (D × Lam) := orb (X.rot p) (a, 0)

lemma loc_O (a : D) : LocOn (fun p => X.L p (a, 0)) (X.O a) := by
  obtain ⟨L, hL⟩ := LocOn.pi fun i : Fin (X.N + 1) => X.loc_iter a i
  refine ⟨L, fun p q hp hq e => ?_⟩
  have key : ∀ i ≤ X.N, (X.rot p)^[i] (a, 0) = (X.rot q)^[i] (a, 0) := fun i hi =>
    congrFun (hL p q hp hq e) ⟨i, by omega⟩
  obtain ⟨p1, p2, -⟩ := X.cyc p _ hp
  obtain ⟨q1, q2, -⟩ := X.cyc q _ hq
  change _ ≤ X.N at p2 q2
  change 0 < minimalPeriod (X.rot p) _ at p1
  change 0 < minimalPeriod (X.rot q) _ at q1
  change minimalPeriod (X.rot p) _ ≤ X.N at p2
  change minimalPeriod (X.rot q) _ ≤ X.N at q2
  have hper : minimalPeriod (X.rot p) (a, 0) = minimalPeriod (X.rot q) (a, 0) := by
    apply le_antisymm
    · refine IsPeriodicPt.minimalPeriod_le q1 ?_
      change _ = _; rw [key _ q2]; exact iterate_minimalPeriod
    · refine IsPeriodicPt.minimalPeriod_le p1 ?_
      change _ = _; rw [← key _ p2]; exact iterate_minimalPeriod
  unfold O orb
  rw [← hper]
  exact Finset.image_congr fun i hi => key i (by simp at hi; omega)

lemma card_O (a : D) (p : Pl) : (X.O a p).card = minimalPeriod (X.rot p) (a, 0) := card_orb

/-- Mass sent from `d` to `e` at `p`. -/
def K (p : Pl) (d e : D × Lam) : ℝ :=
  open Classical in
  if X.L p d ∧ e ∈ orb (X.rot p) d ∧ X.B e.1 = true then
    1 / (2 * ((orb (X.rot p) d).card : ℝ)) else 0

lemma K_pos {p : Pl} {d e : D × Lam} (h : X.L p d ∧ e ∈ orb (X.rot p) d ∧ X.B e.1 = true) :
    X.K p d e = 1 / (2 * ((orb (X.rot p) d).card : ℝ)) := if_pos h

lemma K_neg {p : Pl} {d e : D × Lam} (h : ¬ (X.L p d ∧ e ∈ orb (X.rot p) d ∧ X.B e.1 = true)) :
    X.K p d e = 0 := if_neg h

lemma K_mv (h : Lam) (p : Pl) (d e : D × Lam) : X.K (p + proj h) (mvD h d) (mvD h e) = X.K p d e := by
  by_cases hd : X.L p d
  · have hm : mvD h e ∈ orb (X.rot (p + proj h)) (mvD h d) ↔ e ∈ orb (X.rot p) d := by
      rw [X.orb_mv h hd]; simp [(mvD_inj h).eq_iff]
    have hc : (X.L (p + proj h) (mvD h d) ∧ mvD h e ∈ orb (X.rot (p + proj h)) (mvD h d) ∧
        X.B (mvD h e).1 = true) ↔ (X.L p d ∧ e ∈ orb (X.rot p) d ∧ X.B e.1 = true) := by
      rw [X.L_mv, hm, mvD_fst]
    by_cases h' : X.L p d ∧ e ∈ orb (X.rot p) d ∧ X.B e.1 = true
    · rw [X.K_pos h', X.K_pos (hc.2 h'), X.orb_mv h hd,
        Finset.card_image_of_injective _ (mvD_inj h)]
    · rw [X.K_neg h', X.K_neg (mt hc.1 h')]
  · rw [X.K_neg (p := p) fun h' => hd h'.1, X.K_neg fun h' => hd ((X.L_mv _ _ _).1 h'.1)]

lemma loc_K (a : D) (e : D × Lam) : Loc fun p => X.K p (a, 0) e := by
  refine (((X.loc_O a).map fun s : Finset (D × Lam) =>
    if e ∈ s ∧ X.B e.1 = true then 1 / (2 * (s.card : ℝ)) else 0).toLoc (X.loc_L a) 0).congr
    fun p => ?_
  by_cases hp : X.L p (a, 0) <;> simp [K, O, hp]

lemma int_K (a : D) (e : D × Lam) : Integrable fun p => X.K p (a, 0) e :=
  integrable_of_loc (X.loc_K a e) ((X.bdd_L a).mono fun p hp => by
    by_contra h; exact hp (if_neg fun h' => h h'.1))

lemma finite_O (a : D) : {e : D × Lam | ∃ p, X.L p (a, 0) ∧ e ∈ X.O a p}.Finite := by
  refine (((X.loc_O a).finite_image (X.loc_L a)).biUnion fun s _ => s.finite_toSet).subset ?_
  rintro e ⟨p, hp, he⟩
  exact mem_biUnion (x := X.O a p) ⟨p, hp, rfl⟩ he

/-- All offsets occurring in vertex cycles. -/
def H : Finset Lam :=
  (Set.finite_iUnion X.finite_O).toFinset.image Prod.snd

lemma mem_H {a : D} {p : Pl} {e : D × Lam} (hp : X.L p (a, 0)) (he : e ∈ X.O a p) :
    e.2 ∈ X.H :=
  Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨a, p, hp, he⟩))

/-- Vertex share of `(a, 0)`. -/
def vs (a : D) (p : Pl) : ℝ :=
  open Classical in if X.L p (a, 0) then 1 / (minimalPeriod (X.rot p) (a, 0) : ℝ) else 0

/-- Share received by `(b, 0)`. -/
def rs (b : D) : Pl → ℝ := ind (fun q => X.L q (b, 0)) (if X.B b = true then 1 / 2 else 0)

lemma sum_sent (a : D) (p : Pl) : ∑ b, ∑ h ∈ X.H, X.K p (a, 0) (b, h) = X.vs a p := by
  by_cases hp : X.L p (a, 0)
  · obtain ⟨h1, -, h3⟩ := X.cyc p _ hp
    have hsub : X.O a p ⊆ Finset.univ ×ˢ X.H := fun e he =>
      Finset.mem_product.2 ⟨Finset.mem_univ _, X.mem_H hp he⟩
    have : ∑ e ∈ Finset.univ ×ˢ X.H, X.K p (a, 0) e = X.vs a p := by
      simp only [K, vs, hp, true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (Finset.univ ×ˢ X.H).filter (fun e => e ∈ orb (X.rot p) (a, 0) ∧ X.B e.1 = true) =
          (orb (X.nx ∘ X.tw p) (a, 0)).filter fun e => X.B e.1 = true := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
      rw [this, h3, card_orb]
      push_cast; ring
    rwa [Finset.sum_product] at this
  · simp [K, vs, hp]

lemma K_shift (a b : D) (h : Lam) (q : Pl) :
    X.K (q + proj h) (a, 0) (b, h) = X.K q (a, -h) (b, 0) := by
  have := X.K_mv h q (a, -h) (b, 0)
  simpa [mvD] using this

lemma sum_recv (b : D) (q : Pl) :
    ∑ a, ∑ h ∈ X.H, X.K (q + proj h) (a, 0) (b, h) = X.rs b q := by
  simp only [K_shift]
  by_cases hq : X.L q (b, 0)
  swap
  · rw [rs, ind_neg hq]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun h _ => X.K_neg ?_
    rintro ⟨h1, h2, -⟩
    obtain ⟨i, hi⟩ := (mem_orb (X.cyc q _ h1).1).1 h2
    exact hq (hi ▸ X.iter_L h1 i)
  rw [rs, ind_pos hq]
  obtain ⟨h1, -, -⟩ := X.cyc q _ hq
  change 0 < minimalPeriod (X.rot q) _ at h1
  have hmem : ∀ d, X.L q d → ((b, 0) ∈ orb (X.rot q) d ↔ d ∈ orb (X.rot q) (b, 0)) := by
    intro d hd
    have hd1 : 0 < minimalPeriod (X.rot q) d := (X.cyc q _ hd).1
    exact ⟨fun h => by rw [orb_eq hd1 h]; exact self_mem_orb hd1,
      fun h => by rw [orb_eq h1 h]; exact self_mem_orb h1⟩
  have hLd : ∀ d ∈ orb (X.rot q) (b, 0), X.L q d := fun d hd => by
    obtain ⟨i, rfl⟩ := (mem_orb h1).1 hd; exact X.iter_L hq i
  let T : Finset (D × Lam) := (Finset.univ ×ˢ X.H).image fun e : D × Lam => (e.1, -e.2)
  have hsub : orb (X.rot q) (b, 0) ⊆ T := by
    rintro ⟨a, g⟩ hd
    refine Finset.mem_image.2 ⟨(a, -g), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have hL := hLd _ hd
    have e1 : mvD g (a, (0 : Lam)) = (a, g) := by simp [mvD]
    have hL0 : X.L (q - proj g) (a, 0) := (X.L_iff q (a, g)).1 hL
    have := X.orb_mv g hL0
    rw [sub_add_cancel, e1] at this
    have h2 := (hmem _ hL).2 hd
    rw [this, Finset.mem_image] at h2
    obtain ⟨⟨c, k⟩, hk, e2⟩ := h2
    simp only [mvD, Prod.mk.injEq] at e2
    have : k = -g := eq_neg_of_add_eq_zero_left e2.2
    subst this
    exact X.mem_H (e := (c, -g)) hL0 hk
  have : ∑ d ∈ T, X.K q d (b, 0) = if X.B b = true then 1 / 2 else 0 := by
    by_cases hB : X.B b = true
    swap
    · simp [K, hB]
    rw [if_pos hB, ← Finset.sum_subset hsub fun d _ hd => X.K_neg fun h => hd ((hmem d h.1).1 h.2.1)]
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (2 * ((orb (X.rot q) (b, 0)).card : ℝ)))
      fun d hd => by
        rw [X.K_pos ⟨hLd d hd, (hmem d (hLd d hd)).2 hd, hB⟩, orb_eq h1 hd]]
    rw [Finset.sum_const, nsmul_eq_mul, card_orb]
    have : (minimalPeriod (X.rot q) (b, 0) : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    field_simp
  rw [← this, Finset.sum_image (fun x _ y _ e => by simpa [Prod.ext_iff] using e), Finset.sum_product]

lemma int_sum {ι : Type*} (s : Finset ι) {f : ι → Pl → ℝ} (h : ∀ i, Integrable (f i)) :
    Integrable fun p => ∑ i ∈ s, f i p := integrable_finsetSum s fun i _ => h i

lemma int_vs (a : D) : Integrable (X.vs a) := by
  have : X.vs a = fun p => ∑ b, ∑ h ∈ X.H, X.K p (a, 0) (b, h) :=
    funext fun p => (X.sum_sent a p).symm
  rw [this]; exact int_sum _ fun b => int_sum _ fun h => X.int_K a _

lemma transport : ∑ a, ∫ p, X.vs a p = ∑ b, ∫ q, X.rs b q := by
  have h1 : ∀ a, ∫ p, X.vs a p = ∑ b, ∑ h ∈ X.H, ∫ p, X.K p (a, 0) (b, h) := fun a => by
    simp only [← X.sum_sent]
    rw [integral_finsetSum _ fun b _ => int_sum _ fun h => X.int_K a _]
    exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun h _ => X.int_K a _
  have hi : ∀ a b h, Integrable fun q => X.K (q + proj h) (a, 0) (b, h) := fun a b h =>
    (X.int_K a _).comp_add_right _
  have h2 : ∀ b, ∫ q, X.rs b q = ∑ a, ∑ h ∈ X.H, ∫ p, X.K p (a, 0) (b, h) := fun b => by
    rw [show X.rs b = fun q => ∑ a, ∑ h ∈ X.H, X.K (q + proj h) (a, 0) (b, h) from
      funext fun q => (X.sum_recv b q).symm]
    rw [integral_finsetSum _ fun a _ => int_sum _ fun h => hi a b h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun h _ => hi a b h]
    exact Finset.sum_congr rfl fun h _ =>
      integral_add_right_eq_self (fun p => X.K p (a, 0) (b, h)) _
  simp only [h1, h2]
  exact Finset.sum_comm

lemma weight_eq (a : D) (p : Pl) :
    X.surf.weight (Fintype.equivFin D a) p = X.vs a p + ind (fun p => X.L p (a, 0)) (-(1 / 6)) p := by
  change (if (X.st (Fintype.equivFin D a) p).isSome then
    1 / (minimalPeriod (rotAt X.st p) (Fintype.equivFin D a, 0) : ℝ) +
      1 / (minimalPeriod (nextAt X.st p) (Fintype.equivFin D a, 0) : ℝ) - 1 / 2 else 0) = _
  have e : ((Fintype.equivFin D a, 0) : Dart _) = enc (a, 0) := rfl
  rw [e]
  have hs : (X.st (Fintype.equivFin D a) p).isSome ↔ X.L p (a, 0) := by
    unfold st; rw [e, dec_enc]; split_ifs with h <;> simp [h]
  by_cases hp : X.L p (a, 0)
  · rw [if_pos (hs.2 hp), ind_pos hp, X.per_rot hp, X.per_next hp]
    simp only [hp, if_true, vs]
    push_cast; ring
  · rw [if_neg (mt hs.1 hp), ind_neg hp]; simp [hp, vs]

/-- The Euler characteristic of a net. -/
theorem euler_surf : X.surf.euler =
    ∑ a, ((if X.B a = true then 1 / 2 else 0) - 1 / 6) * area fun p => X.L p (a, 0) := by
  change ∑ t : Fin (Fintype.card D), ∫ p, X.surf.weight t p = _
  rw [← (Fintype.equivFin D).sum_comp]
  simp only [weight_eq]
  have : ∀ a, ∫ p, (X.vs a p + ind (fun p => X.L p (a, 0)) (-(1 / 6)) p) =
      (∫ p, X.vs a p) + -(1 / 6) * area fun p => X.L p (a, 0) := fun a => by
    rw [integral_add (X.int_vs a) (integrable_of_loc (loc_ind (X.loc_L a) _)
      (bdd_ind (X.bdd_L a) _)), area_eq_ind]
  simp only [this, Finset.sum_add_distrib, X.transport]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rs, area_eq_ind]; ring

end Net
end GapLabelling.Shared
end
end
