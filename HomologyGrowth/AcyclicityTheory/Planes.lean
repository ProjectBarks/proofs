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

public import HomologyGrowth.AcyclicityTheory.Carrier
public import HomologyGrowth.AcyclicityTheory.Bridge

@[expose] public section

/-!
# The complex of orthogonal planes of signature `(1,1)` (Lemma 4.6)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical Shared

/-- The clique complex of a relation on a vertex set. -/
def clique {α : Type*} (P : α → Prop) (R : α → α → Prop) (σ : Finset α) : Prop :=
  (∀ x ∈ σ, P x) ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → R x y

theorem isCplx_clique {α : Type*} (P : α → Prop) (R : α → α → Prop) : IsCplx (clique P R) :=
  ⟨⟨by simp, by simp⟩, fun s t hs hts => ⟨fun x hx => hs.1 x (hts hx), fun x hx y hy => hs.2 x (hts hx) y (hts hy)⟩⟩

theorem clique_insert {α : Type*} {P : α → Prop} {R : α → α → Prop} (hR : ∀ x y, R x y → R y x)
    {v : α} {σ : Finset α} (hv : v ∉ σ) : clique P R (insert v σ) ↔ clique P R σ ∧ P v ∧ ∀ x ∈ σ, R v x := by
  simp only [clique, Finset.forall_mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h2, fun x hx y hy => (h4 x hx).2 y hy⟩, h1, fun x hx => h3.2 x hx fun e => hv (e ▸ hx)⟩
  · rintro ⟨⟨h2, h4⟩, h1, h3⟩
    exact ⟨⟨h1, h2⟩, ⟨fun h => absurd rfl h, fun x hx _ => h3 x hx⟩,
      fun x hx => ⟨fun _ => hR _ _ (h3 x hx), h4 x hx⟩⟩

/-- The link of `σ` inside the full subcomplex on `Y`. -/
theorem link_clique {α : Type*} {P Q Y Z : α → Prop} {R : α → α → Prop} (hR : ∀ x y, R x y → R y x)
    {σ : Finset α} (hσ : clique P R σ) (hZ : ∀ x ∈ σ, Z x)
    (hQ : ∀ x, Q x ↔ P x ∧ Z x ∧ Y x ∧ ∀ y ∈ σ, x ≠ y ∧ R x y) :
    full (linkS (full (clique P R) Z) σ) Y = clique Q R := by
  apply cplx_ext; intro τ
  constructor
  · rintro ⟨⟨hd, ⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun x hx => (hQ x).2 ⟨h1 x (Finset.mem_union_right _ hx), h3 x (Finset.mem_union_right _ hx), h4 x hx,
      fun y hy => ?_⟩, fun x hx y hy => h2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
    have hne : x ≠ y := fun e => Finset.disjoint_left.1 hd hy (e ▸ hx)
    exact ⟨hne, h2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hne⟩
  · rintro ⟨h1, h2⟩
    have h1' := fun x hx => (hQ x).1 (h1 x hx)
    refine ⟨⟨Finset.disjoint_right.2 fun x hx hy => ((h1' x hx).2.2.2 x hy).1 rfl, ⟨?_, ?_⟩, ?_⟩,
      fun x hx => (h1' x hx).2.2.1⟩
    · intro x hx; exact (Finset.mem_union.1 hx).elim (hσ.1 x) fun h => (h1' x h).1
    · intro x hx y hy hne
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · exact hσ.2 x hx y hy hne
      · exact hR _ _ ((h1' y hy).2.2.2 x hx).2
      · exact ((h1' x hx).2.2.2 y hy).2
      · exact h2 x hx y hy hne
    · intro x hx; exact (Finset.mem_union.1 hx).elim (hZ x) fun h => (h1' x h).2.1


theorem acyc_one {α : Type*} [Orient α] {K : Finset α → Prop} {v : α} (hv : K {v}) : Acyc K 1 := by
  intro n hn c hc _
  obtain rfl : n = 0 := by omega
  refine ⟨cone v c, Supp.cone v hc fun t ht _ => ?_, ?_⟩
  · rw [Finset.card_eq_zero.1 ht.2]; exact ⟨hv, rfl⟩
  · have : bd c = 0 := by
      refine Supp.ind hc (motive := fun c => bd c = 0) (by simp) (fun c d h h' => by simp [h, h']) ?_
      intro t a ht; rw [Finset.card_eq_zero.1 ht.2]; simp [bd1]
    simpa [this] using bd_cone v c

namespace SL

variable {α : Type} [CompleteLattice α] (s : SigLat α)

theorem comm {A B : α} : A ≤ s.perp B ↔ B ≤ s.perp A :=
  ⟨fun h => s.perp_perp B ▸ s.perp_anti _ _ h, fun h => s.perp_perp A ▸ s.perp_anti _ _ h⟩

theorem le_perp_sup {W A B : α} : W ≤ s.perp (A ⊔ B) ↔ W ≤ s.perp A ∧ W ≤ s.perp B := by
  rw [comm, sup_le_iff, comm (B := A), comm (B := B)]

theorem sup_perp (A : α) : A ⊔ s.perp A = ⊤ := by
  have : s.perp (A ⊔ s.perp A) ≤ ⊥ := by
    rw [← s.inf_perp A]
    exact le_inf (by simpa [s.perp_perp] using s.perp_anti _ _ (le_sup_right : s.perp A ≤ A ⊔ s.perp A))
      (s.perp_anti _ _ le_sup_left)
  have h := s.perp_anti _ _ this
  rw [s.perp_perp] at h
  exact top_le_iff.1 (le_top.trans ((s.perp_perp ⊤ ▸ s.perp_anti _ _ bot_le : s.perp ⊥ ≥ ⊤).trans h))

def dim (A : α) : ℕ := s.p A + s.q A

theorem sig_block {T U : α} (h : T ≤ U) :
    s.p T + s.p (U ⊓ s.perp T) = s.p U ∧ s.q T + s.q (U ⊓ s.perp T) = s.q U := by
  have e : T ⊔ U ⊓ s.perp T = U := by rw [inf_comm, s.modular _ _ _ h, sup_perp, top_inf_eq]
  have h1 := s.p_sup T (U ⊓ s.perp T) inf_le_right
  have h2 := s.q_sup T (U ⊓ s.perp T) inf_le_right
  rw [e] at h1 h2; exact ⟨h1.symm, h2.symm⟩

def neg : SigLat α :=
  { s with
    p := s.q, q := s.p
    dim_add := fun a b => by have := s.dim_add a b; omega
    p_bot := s.q_bot, q_bot := s.p_bot
    eq_bot := fun a h => s.eq_bot a (by omega)
    p_sup := s.q_sup, q_sup := s.p_sup
    exists_pos := fun a h => (s.exists_neg a h).imp fun l h => ⟨h.1, h.2.2, h.2.1⟩
    exists_neg := fun a h => (s.exists_pos a h).imp fun l h => ⟨h.1, h.2.2, h.2.1⟩ }

/-- `W` is a plane of signature `(1,1)` in `U`. -/
def IsPlane (U W : α) : Prop := W ≤ U ∧ s.p W = 1 ∧ s.q W = 1

def Orth (A B : α) : Prop := B ≤ s.perp A

theorem orth_symm (A B : α) (h : Orth s A B) : Orth s B A := (comm s).1 h

abbrev frames (U : α) : Finset α → Prop := clique (IsPlane s U) (Orth s)

def fspan (σ : Finset α) : α := σ.sup id

theorem le_perp_fspan {σ : Finset α} {W : α} :
    W ≤ s.perp (fspan σ) ↔ ∀ X ∈ σ, W ≤ s.perp X := by
  rw [comm, fspan, Finset.sup_le_iff]
  exact forall₂_congr fun X _ => comm s

theorem fspan_le {σ : Finset α} {U : α} : fspan σ ≤ U ↔ ∀ X ∈ σ, X ≤ U :=
  Finset.sup_le_iff

theorem frames_sig {U : α} {σ : Finset α} (h : frames s U σ) :
    s.p (fspan σ) = σ.card ∧ s.q (fspan σ) = σ.card := by
  induction σ using Finset.induction_on with
  | empty => simp [fspan, s.p_bot, s.q_bot]
  | insert W σ hW ih =>
    obtain ⟨h1, h2, h3⟩ := (clique_insert (orth_symm s) hW).1 h
    have ho : fspan σ ≤ s.perp W := fspan_le.2 h3
    obtain ⟨i1, i2⟩ := ih h1
    have e : fspan (insert W σ) = W ⊔ fspan σ := Finset.sup_insert
    rw [e, s.p_sup _ _ ho, s.q_sup _ _ ho, i1, i2, h2.2.1, h2.2.2, Finset.card_insert_of_notMem hW]; omega

theorem ne_of_orth {U W X : α} (h : IsPlane s U W) (ho : W ≤ s.perp X) : W ≠ X := by
  rintro rfl
  have := h.2.1
  rw [show W = ⊥ by rw [← s.inf_perp W, inf_eq_left.2 ho], s.p_bot] at this; omega

def SigOK (k : ℕ) (U : α) : Prop :=
  2 * k ≤ s.p U + 1 ∧ 2 * k ≤ s.q U + 1 ∧ 4 * k ≤ s.p U + s.q U + 1

theorem sig_sup_line {S L : α} (hL : s.p L + s.q L = 1) :
    s.p S ≤ s.p (S ⊔ L) ∧ s.q S ≤ s.q (S ⊔ L) ∧
      s.p (S ⊔ L) + s.q (S ⊔ L) ≤ s.p S + s.q S + 1 := by
  have := sig_block s (le_sup_left : S ≤ S ⊔ L)
  have := s.dim_add S L; omega

theorem exists_plane {U : α} (hp : 1 ≤ s.p U) (hq : 1 ≤ s.q U) : ∃ L L', L ≤ U ∧ s.p L = 1 ∧ s.q L = 0 ∧
    L' ≤ U ⊓ s.perp L ∧ s.p L' = 0 ∧ s.q L' = 1 ∧ IsPlane s U (L ⊔ L') := by
  obtain ⟨L, hL, l1, l2⟩ := s.exists_pos U hp
  have := sig_block s hL
  obtain ⟨L', hL', n1, n2⟩ := s.exists_neg (U ⊓ s.perp L) (by omega)
  have ho := hL'.trans inf_le_right
  exact ⟨L, L', hL, l1, l2, hL', n1, n2, sup_le hL (hL'.trans inf_le_left),
    by rw [s.p_sup _ _ ho]; omega, by rw [s.q_sup _ _ ho]; omega⟩

attribute [local instance] Orient.ofLT

/-- The inductive step of Lemma 4.6 when the positive index is the larger one. -/
theorem frames_step {U : α} {k : ℕ} (hk : 2 ≤ k) (hU : SigOK s k U) (hpq : s.q U ≤ s.p U)
    (ih : ∀ U' : α, dim s U' < dim s U → ∀ k', SigOK s k' U' → Acyc (frames s U') k') :
    Acyc (frames s U) k := by
  obtain ⟨hp, hq, hpq'⟩ := hU
  obtain ⟨L, L', hLU, l1, l2, hL'M, n2', n1', he⟩ := exists_plane s (U := U) (by omega) (by omega)
  set M := U ⊓ s.perp L
  set e := L ⊔ L'
  have hperp_e : ∀ W, W ≤ s.perp e ↔ W ≤ s.perp L ∧ W ≤ s.perp L' := fun W => le_perp_sup s
  have est : ∀ (T : α) (m : ℕ), 1 ≤ m → T ≤ U → m ≤ s.p T → m ≤ s.q T →
      s.p T ≤ m + 2 → s.q T ≤ m + 1 → s.p T + s.q T ≤ 2 * m + 2 →
      Acyc (frames s (U ⊓ s.perp T)) (k - m) := by
    intro T m hm hTU a1 a2 a3 a4 a5
    obtain ⟨b1, b2⟩ := sig_block s hTU
    refine ih _ (by unfold dim; omega) _ ?_
    unfold SigOK; omega
  have hK : IsCplx (frames s U) := isCplx_clique _ _
  let Z : α → Prop := fun W => W = e ∨ W ≤ M
  let Y : α → Prop := fun W => W = e ∨ W ≤ s.perp e
  have hY1 : Acyc (full (frames s U) Z) k := by
    refine acyc_attach k Y (hK.full Z) ?_ ?_
    · refine acyc_cone e (fun σ hσ => ?_) k
      by_cases heσ : e ∈ σ
      · convert hσ; convert Finset.insert_eq_of_mem heσ
      refine ⟨⟨(clique_insert (orth_symm s) heσ).2 ⟨hσ.1.1, he, fun W hW => (hσ.2 W hW).resolve_left fun h => heσ (h ▸ hW)⟩,
        ?_⟩, ?_⟩ <;> rw [Finset.forall_mem_insert]
      · exact ⟨Or.inl rfl, hσ.1.2⟩
      · exact ⟨Or.inl rfl, hσ.2⟩
    · intro σ hne hσ hσY
      have hσM : ∀ W ∈ σ, W ≤ M := fun W hW => (hσ.2 W hW).resolve_left fun h => hσY W hW (Or.inl h)
      obtain ⟨c1, c2⟩ := frames_sig s hσ.1
      have hSM : fspan σ ≤ M := fspan_le.2 hσM
      obtain ⟨d1, d2, d3⟩ := sig_sup_line s (S := fspan σ) (L := L') (by omega)
      have hTM : fspan σ ⊔ L' ≤ M := sup_le hSM hL'M
      have t1 := s.p_sup _ _ (hTM.trans inf_le_right)
      have t2 := s.q_sup _ _ (hTM.trans inf_le_right)
      have := est (L ⊔ (fspan σ ⊔ L')) σ.card (Finset.card_pos.2 hne) (sup_le hLU (hTM.trans inf_le_left))
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [link_clique (orth_symm s) hσ.1 hσ.2 (Q := IsPlane s (U ⊓ s.perp (L ⊔ (fspan σ ⊔ L')))) ?_]
      · exact this
      intro W
      constructor
      · rintro ⟨h0, h5⟩
        have h1 : W ≤ U := h0.trans inf_le_left
        obtain ⟨h2, h3, h4⟩ := (le_perp_sup s).1 (h0.trans inf_le_right) |>.imp_right (le_perp_sup s).1
        exact ⟨⟨h1, h5⟩, Or.inr (le_inf h1 h2), Or.inr ((hperp_e W).2 ⟨h2, h4⟩),
          fun X hX => ⟨ne_of_orth s ⟨h1, h5⟩ ((le_perp_fspan s).1 h3 X hX), (comm s).1 ((le_perp_fspan s).1 h3 X hX)⟩⟩
      · rintro ⟨⟨h1, h5⟩, -, h6, h7⟩
        rcases h6 with rfl | h6
        · obtain ⟨X, hX⟩ := hne
          exact absurd (h7 X hX).2 fun h => hσY X hX (Or.inr h)
        · obtain ⟨h2, h4⟩ := (hperp_e W).1 h6
          exact ⟨le_inf h1 ((le_perp_sup s).2 ⟨h2, (le_perp_sup s).2
            ⟨(le_perp_fspan s).2 fun X hX => (comm s).1 (h7 X hX).2, h4⟩⟩), h5⟩
  refine acyc_attach k Z hK hY1 fun σ hne hσ hσZ => ?_
  obtain ⟨c1, c2⟩ := frames_sig s hσ
  have hSU : fspan σ ≤ U := fspan_le.2 fun W hW => (hσ.1 W hW).1
  obtain ⟨d1, d2, d3⟩ := sig_sup_line s (S := fspan σ) (L := L) (by omega)
  have := est (fspan σ ⊔ L) σ.card (Finset.card_pos.2 hne) (sup_le hSU hLU)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfull : full (frames s U) (fun _ => True) = frames s U := cplx_ext fun σ => by simp [full]
  rw [← hfull, link_clique (orth_symm s) hσ (fun _ _ => trivial) (Q := IsPlane s (U ⊓ s.perp (fspan σ ⊔ L))) ?_]
  · exact this
  intro W
  constructor
  · rintro ⟨h0, h5⟩
    have h1 : W ≤ U := h0.trans inf_le_left
    obtain ⟨h3, h4⟩ := (le_perp_sup s).1 (h0.trans inf_le_right)
    exact ⟨⟨h1, h5⟩, trivial, Or.inr (le_inf h1 h4),
      fun X hX => ⟨ne_of_orth s ⟨h1, h5⟩ ((le_perp_fspan s).1 h3 X hX), (comm s).1 ((le_perp_fspan s).1 h3 X hX)⟩⟩
  · rintro ⟨⟨h1, h5⟩, -, h6, h7⟩
    rcases h6 with rfl | h6
    · obtain ⟨X, hX⟩ := hne
      exact absurd (Or.inr (le_inf (hσ.1 X hX).1 ((hperp_e X).1 (h7 X hX).2).1)) (hσZ X hX)
    · exact ⟨le_inf h1 ((le_perp_sup s).2 ⟨(le_perp_fspan s).2 fun X hX => (comm s).1 (h7 X hX).2,
        h6.trans inf_le_right⟩), h5⟩

theorem frames_neg (U : α) : frames (neg s) U = frames s U := by
  unfold frames; congr 1; funext W; unfold IsPlane
  exact propext ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

theorem acyc_frames_aux (n : ℕ) : ∀ (s : SigLat α) (U : α), dim s U = n →
    ∀ k, SigOK s k U → Acyc (frames s U) k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s U hn k hU
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact acyc_zero _
    obtain ⟨_, _, -, -, -, -, -, -, hW⟩ := exists_plane s (U := U) (by have := hU.1; omega) (by have := hU.2.1; omega)
    exact (acyc_one (K := frames s U) ⟨by simpa using hW, by simp⟩).mono (by omega)
  have ih' : ∀ (t : SigLat α) (U' : α), dim t U' < n → ∀ k', SigOK t k' U' →
      Acyc (frames t U') k' := fun t U' h => ih _ h t U' rfl
  rcases le_total (s.q U) (s.p U) with h | h
  · exact frames_step s hk hU h fun U' h => ih' s U' (hn ▸ h)
  · rw [← frames_neg]
    refine frames_step (neg s) hk ?_ h fun U' h => ih' (neg s) U' ?_
    · obtain ⟨a, b, c⟩ := hU
      change 2 * k ≤ s.q U + 1 ∧ 2 * k ≤ s.p U + 1 ∧ 4 * k ≤ s.q U + s.p U + 1; omega
    · change s.q U' + s.p U' < s.q U + s.p U at h
      change s.q U' + s.p U' < n; unfold dim at hn; omega

end SL

/-- The statement `PlanesC`: Lemma 4.6 for the face poset of `F(U)`. -/
theorem planesC : PlanesC := fun α _ L U w _ h1 h2 => by
  let _ : Orient α := Orient.ofLT α
  refine ((SL.acyc_frames_aux _ L U rfl w ⟨by omega, by omega, by omega⟩).subdiv
    (isCplx_clique _ _)).congr (fun σ => ?_) |>.toShared
  exact and_congr_right fun _ => and_congr_right fun _ => Iff.rfl

end
end AcyclicityTheory
