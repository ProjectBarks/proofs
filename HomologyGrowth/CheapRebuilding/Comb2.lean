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

public import HomologyGrowth.CheapRebuilding.Comb

@[expose] public section

/-!
# The combination theorem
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
variable {G : Type} [Group G]

namespace Cx
variable {X Y : Cx G}

variable (G) in
/-- `G` has a finite partial resolution that is cheap in augmented degrees `< K`. -/
def CheapAt (K : ℕ) : Prop := ∃ (X : Cx G) (n : ℕ), K ≤ n ∧ X.Res n ∧ X.Cheap K

theorem cheap_pt (K : ℕ) : (pt G).Cheap K := cheapF_empty _ _ fun o => absurd rfl o.2

/-- **Combination theorem**, abstract form. -/
theorem cheapAt_of_cx (hG : FP G) {K : ℕ} (hK : 1 ≤ K) (hX : X.Good) (aX : X.Aug)
    (hex : X.Ex (K - 1))
    (hst : ∀ b, X.deg b ≠ 0 → X.deg b < K → CheapAt (X.A.stab b) (K + 1 - X.deg b)) :
    CheapAt G K := by
  obtain ⟨C, hC⟩ := hG K
  obtain ⟨f, hf, of⟩ := exists_cmp hC.good hX hC.free hC.aug aX hex
  obtain ⟨p, hp, fin, hf', of'⟩ := exists_fin_sub hX aX hC.fin hf of
  have hX' := hp.good hX
  have : Finite hp.cx.A.Orb := fin
  have : ∀ m (j : hp.cx.Lvl m), ∃ R : Cx (hp.cx.A.stab j.rep), m < K - 1 →
      R.Res (K - m) ∧ R.Cheap (K - m) := fun m j => by
    by_cases hm : m < K - 1
    · have h := hst j.rep.1 (by change hp.cx.deg j.rep ≠ 0; rw [Lvl.rep, j.2]; omega)
        (by change hp.cx.deg j.rep < K; rw [Lvl.rep, j.2]; omega)
      rw [show X.deg j.rep.1 = m + 1 from j.2, ← hp.stab_eq,
        show K + 1 - (m + 1) = K - m by omega] at h
      obtain ⟨R, n, hn, hR, hc⟩ := h
      obtain ⟨R', hR'⟩ := hR.trunc hn
      exact ⟨R', fun _ => ⟨hR', hc.of_res hR' hR le_rfl (by omega)⟩⟩
    · exact ⟨pt _, fun h => absurd h hm⟩
  choose R hR using this
  obtain ⟨Y, q, S, hY⟩ : ∃ (Y : Cx G) (q : Mp Y.B hp.cx.B),
      Stage hp.cx Y (K - 1) K q ∧ Y.Cheap K := by
    suffices ∀ m ≤ K - 1, ∃ (Y : Cx G) (q : Mp Y.B hp.cx.B), Stage hp.cx Y m K q ∧ Y.Cheap K
      from this _ le_rfl
    intro m
    induction m with
    | zero =>
      obtain ⟨q, S⟩ := stage_zero hX' (hp.aug aX) K
      exact fun _ => ⟨_, q, S, cheap_pt K⟩
    | succ m ih =>
      intro hm
      obtain ⟨Y, q, S, hY⟩ := ih (by omega)
      have hR1 := fun j => (hR m j (by omega)).1
      obtain ⟨f, c, e, s, S'⟩ := stage_ind hX' fin (by omega) S R hR1
      have : ∀ j, Finite (R m j).A.Orb := fun j => (hR1 j).fin
      have : Finite (IndI hp.cx Lvl.rep (R m)) := inferInstance
      refine ⟨_, _, S', cheap_cone (P := Fam.P R m) (ind_good hR1) S.good S.free S.fin
        (fc_ind hR1) id Function.injective_id (fun _ _ => rfl) (fun _ => rfl)
        Function.surjective_id (fun c => by rw [push_id, push_id]) c e s free_isFree free_fin
        (cheap_ind hR1 (by omega) fun j => ?_) hY⟩
      rw [show K - 1 + 1 - m = K - m by omega]
      exact (hR m j (by omega)).2
  obtain ⟨f1, hf1, of1, -⟩ := exists_lift' hC.good S.good hX' hC.free hC.aug S.aug (hp.aug aX)
    ⟨S.map.mono (Nat.sub_le K 1), S.surj, fun r hr => S.ker r (by omega)⟩ S.ov hf' of'
  obtain ⟨g, hg, og⟩ := exists_cmp S.good hC.good S.free S.aug hC.aug hC.ex
  obtain ⟨h, eh, sh, h0, hh⟩ := exists_htpy' hC.good hC.good hC.free hC.aug hC.ex
    (map_id (K - 1)) ((hg.mono (Nat.sub_le K 1)).comp hf1) over_id (og.comp of1 hf1)
  exact ⟨C, K, le_rfl, hC, hY.transfer hC.good hC.free hC.fin S.good S.free S.fin hf1
    (by omega) hg le_rfl eh sh h0 hh⟩
variable (G) in
/-- Cheapness of weight `w`. -/
def ChG (w : ℕ) : Prop := w = 0 ∨ (FP G ∧ ∀ k, 1 ≤ k → k ≤ w → CheapAt G (k + 1))

theorem ChG.mono {w w' : ℕ} (h : w' ≤ w) (H : ChG G w) : ChG G w' :=
  H.elim (fun e => .inl (by omega)) fun H => .inr ⟨H.1, fun k h1 h2 => H.2 k h1 (by omega)⟩

theorem ChG.at {w k : ℕ} (H : ChG G w) (h1 : 1 ≤ k) (h2 : k ≤ w) : CheapAt G (k + 1) :=
  H.elim (fun e => by omega) fun H => H.2 k h1 h2

theorem ChG.congr {K L : Subgroup G} {w : ℕ} (e : K = L) (h : ChG K w) : ChG L w := e ▸ h

theorem chG_of {w : ℕ} (hG : FP G) (h : ∀ k, 1 ≤ k → k ≤ w → CheapAt G (k + 1)) : ChG G w :=
  .inr ⟨hG, h⟩

/-! ### Continuation by cells with normal stabilizer -/

theorem stab_coset {J : Type} (N : Subgroup G) [N.Normal] (x : Σ _ : J, G ⧸ N) :
    (Act.cosets fun _ : J => N).stab x = N := by
  induction x using coset_ind (st := fun _ : J => N) with | h j k => ?_
  ext g
  change (⟨j, ((g * k : G) : G ⧸ N)⟩ : Σ _ : J, G ⧸ N) = ⟨j, k⟩ ↔ _
  rw [Sigma.mk.inj_iff, heq_eq_eq, QuotientGroup.eq_iff_div_mem]
  simp only [true_and]
  rw [show g * k / k = g by simp [div_eq_mul_inv]]

theorem stab_inl (A : Act G X.B) {C : Type} (A' : Act G C) (b : X.B) :
    (A.sum A').stab (.inl b) = A.stab b := by
  ext g; exact Sum.inl.injEq _ _ |> iff_of_eq

theorem stab_inr (A : Act G X.B) {C : Type} (A' : Act G C) (c : C) :
    (A.sum A').stab (.inr c) = A'.stab c := by
  ext g; exact Sum.inr.injEq _ _ |> iff_of_eq

/-- Kill all cycles of degree `r` by cells with stabilizer `N`. -/
theorem exists_cont (N : Subgroup G) [N.Normal] (hX : X.Good) (aX : X.Aug) {r : ℕ}
    (top : X.Top r) (hex : X.Ex r) (fix : ∀ g ∈ N, ∀ b, X.A.sm g b = b)
    (Q : ℕ → Subgroup G → Prop) (hQ : ∀ b, X.deg b ≠ 0 → Q (X.deg b) (X.A.stab b))
    (hN : Q (r + 1) N) :
    ∃ Y : Cx G, Y.Good ∧ Y.Aug ∧ Y.Top (r + 1) ∧ Y.Ex (r + 1) ∧
      (∀ g ∈ N, ∀ b, Y.A.sm g b = b) ∧ ∀ b, Y.deg b ≠ 0 → Q (Y.deg b) (Y.A.stab b) := by
  let J := {z : Ch X.B // X.Hm r z ∧ X.d z = 0}
  have fixL : ∀ g ∈ N, ∀ c, X.A.L g c = c := fun g hg c => by
    unfold Act.L; rw [show X.A.sm g = id from funext (fix g hg), push_id]
  have hfix : ∀ (j : J), ∀ g ∈ N, X.A.L g j.1 = j.1 := fun j g hg => fixL g hg _
  refine ⟨X.attach r (fun _ : J => N) Subtype.val, attach_good hX (fun j => j.2) hfix,
    attach_aug aX, ?_, fun s hs => ?_, ?_, ?_⟩
  · rintro (b | b)
    · exact (top b).trans r.le_succ
    · exact le_rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact attach_exAt_of_ne (by omega) (hex s hs)
    · exact attach_exAt hfix fun z hz hd =>
        Submodule.subset_span ⟨⟨z, hz, hd⟩, 1, (X.A.L_one z).symm⟩
  · rintro g hg (b | b)
    · exact congrArg Sum.inl (fix g hg b)
    · exact congrArg Sum.inr ((stab_coset N b).ge hg)
  · rintro (b | b) hb
    · change Q _ (((X.A.sum _)).stab (.inl b))
      rw [stab_inl]; exact hQ b hb
    · change Q _ (((X.A.sum (Act.cosets fun _ : J => N))).stab (.inr b))
      rw [stab_inr, stab_coset]; exact hN

theorem exists_cont' (N : Subgroup G) [N.Normal] (hX : X.Good) (aX : X.Aug) {r : ℕ}
    (top : X.Top r) (hex : X.Ex r) (fix : ∀ g ∈ N, ∀ b, X.A.sm g b = b)
    (Q : ℕ → Subgroup G → Prop) (hQ : ∀ b, X.deg b ≠ 0 → Q (X.deg b) (X.A.stab b))
    (hN : ∀ s, r < s → Q s N) (n : ℕ) :
    ∃ Y : Cx G, Y.Good ∧ Y.Aug ∧ Y.Top (r + n) ∧ Y.Ex (r + n) ∧
      (∀ g ∈ N, ∀ b, Y.A.sm g b = b) ∧ ∀ b, Y.deg b ≠ 0 → Q (Y.deg b) (Y.A.stab b) := by
  induction n with
  | zero => exact ⟨X, hX, aX, top, hex, fix, hQ⟩
  | succ n ih =>
    obtain ⟨Y, a1, a2, a3, a4, a5, a6⟩ := ih
    exact exists_cont N a1 a2 a3 a4 a5 Q a6 (hN _ (by omega))

end Cx

open Cx Shared

theorem ch_normal (N : Subgroup G) [N.Normal] {w : ℕ} (hG : FP G) (hN : ChG N w) : ChG G w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact .inl rfl
  refine chG_of hG fun k h1 h2 => ?_
  let A := Act.of G (G ⧸ N)
  refine cheapAt_of_cx (X := lcx A) hG (by omega) (lcx_good A) (lcx_aug A) (fun r hr z hz hd => ?_)
    fun l hl _ => ?_
  · obtain ⟨c, hc, e⟩ := acyc_univ ((1 : G) : G ⧸ N) _ r hr z
      (mem_chains.2 (Supp.mono hz fun _ h => ⟨trivial, h⟩)) hd
    exact ⟨c, (mem_chains.1 hc).mono fun _ h => h.2, e⟩
  · have e : (lcx A).A.stab l = N := by
      ext g
      rw [mem_lcx_stab]
      constructor
      · intro h
        obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l fun e => hl (by change List.length l = 0; rw [e]; rfl)
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have := h _ hq
        change ((g * x : G) : G ⧸ N) = x at this
        rw [QuotientGroup.eq_iff_div_mem, show g * x / x = g by simp [div_eq_mul_inv]] at this
        exact this
      · intro hg q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change ((g * x : G) : G ⧸ N) = x
        rw [QuotientGroup.eq_iff_div_mem, show g * x / x = g by simp [div_eq_mul_inv]]
        exact hg
    rw [e]
    have : 1 ≤ List.length l := Nat.pos_of_ne_zero hl
    have : List.length l < k + 1 := ‹_›
    rw [show k + 1 + 1 - (lcx A).deg l = (k + 1 - List.length l) + 1 by
      change k + 1 + 1 - List.length l = _; omega]
    exact hN.at (by omega) (by omega)

theorem comb_ch {α : Type} [PartialOrder α] [MulAction G α] (P : Set α) (N : Subgroup G) [N.Normal]
    (a w : ℕ) (hG : FP G) (act : PosetAct G P) (ha : 1 ≤ a) (haw : a ≤ w) (hac : Acyc (ordC P) a)
    (hfix : ∀ g ∈ N, ∀ x ∈ P, g • x = x)
    (hst : ∀ l ∈ ordC P, 1 ≤ l.length → l.length ≤ a → ChG (stabL G l) (w + 1 - l.length))
    (hN : ChG N (w - a)) : ChG G w := by
  refine chG_of hG fun k h1 h2 => ?_
  let hp := (lcplx_ord act).subC.and (SubC.top (lcx_good _) a)
  let Q : ℕ → Subgroup G → Prop := fun s H => s < k + 1 → CheapAt H (k + 1 + 1 - s)
  have hQ : ∀ (s : ℕ) (H : Subgroup G) (v : ℕ), 1 ≤ s → ChG H v → (s < k + 1 → k + 1 - s ≤ v) → Q s H := fun s H v hs h hv hlt => by
    rw [show k + 1 + 1 - s = (k + 1 - s) + 1 by omega]
    exact h.at (by omega) (hv hlt)
  obtain ⟨Y, gY, aY, -, eY, -, qY⟩ := exists_cont' N (X := hp.cx) (hp.good (lcx_good _))
    (hp.aug (lcx_aug _)) (r := a) (fun b => b.2.2)
    (fun r hr => hp.exAt fun z hz hpz hd => by
      obtain ⟨c, hc, e⟩ := hac r hr z (mem_chains.2 (Supp.and hpz hz |> fun h =>
        Supp.mono h fun _ h => ⟨h.1.1, h.2⟩)) hd
      exact ⟨c, (mem_chains.1 hc).mono fun _ h => h.2, (mem_chains.1 hc).mono fun _ h =>
        ⟨h.1, by change List.length _ ≤ a; omega⟩, e⟩)
    (fun g hg b => Subtype.ext ((mem_lcx_stab _ b.1 g).2 fun x hx => hfix g hg x (b.2.1.2 x hx)))
    Q (fun b hb => by
      rw [hp.stab_eq, lcx_stab_eq]
      have hb' : 1 ≤ List.length b.1 := Nat.pos_of_ne_zero hb
      have : List.length b.1 ≤ a := b.2.2
      exact hQ (List.length b.1) _ _ hb' (hst b.1 b.2.1 hb' this) fun _ => by omega)
    (fun s hs => hQ _ _ _ (by omega) hN fun _ => by omega) k
  exact cheapAt_of_cx hG (by omega) gY aY (fun r hr => eY r (by omega)) qY


end
end CheapRebuilding
