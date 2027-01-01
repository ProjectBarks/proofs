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

public import GapLabelling.Sobolev.Good

@[expose] public section

section
/-!
# Certificates for good patches

A certificate for a patch is a spanning tree of the dual graph together with an order in
which the remaining interior sides are determined by walks around interior vertices.
-/

noncomputable section

namespace GapLabelling.Shared.Peel

open GapLabelling.Sobolev Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false


/-- The counterclockwise increment of corner values along a side. -/
theorem sgn_diff (k : ℂ) (v : Fin 4 → ℂ) (s : Fin 4) :
    sgn s * k * (v (sideHi s) - v (sideLo s)) = k * (v (s + 1) - v s) := by
  fin_cases s <;> simp [sgn, sideHi, sideLo] <;> ring

/-- Matching of corners across a gluing. -/
theorem match_iff (v w : Fin 4 → ℂ) (s t : Fin 4) (h : s.1 < 2 ↔ ¬ t.1 < 2) :
    (v (sideLo s) = w (sideLo t) ∧ v (sideHi s) = w (sideHi t)) ↔
      (v (s + 1) = w t ∧ v s = w (t + 1)) := by
  fin_cases s <;> fin_cases t <;> simp [sideHi, sideLo] at h ⊢ <;> exact and_comm

theorem shift_sum (f : ℕ → ℂ) (n : ℕ) (h : f n = f 0) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range n, f i := by
  have := Finset.sum_range_succ f n
  rw [Finset.sum_range_succ', h] at this
  exact add_right_cancel this

section
variable {C : Type} [DecidableEq C] (nb : Nbr C) (P : Finset C)

/-- Both squares at the side lie in the patch. -/
def Ins (h : C × Fin 4) : Prop := h.1 ∈ P ∧ (nb h.1 h.2).1 ∈ P

/-- One step around the vertex at the end of a side. -/
def st (h : C × Fin 4) : C × Fin 4 := ((nb h.1 h.2).1, (nb h.1 h.2).2 - 1)

/-- A closed walk around an interior vertex. -/
def Loop (h : C × Fin 4) (n : ℕ) : Prop :=
  0 < n ∧ (st nb)^[n] h = h ∧ ∀ i < n, Ins nb P ((st nb)^[i] h)

/-- The side belongs to the spanning tree. -/
def Tree (r : C) (up : C → Fin 4) (h : C × Fin 4) : Prop :=
  (h.1 ≠ r ∧ h.2 = up h.1) ∨ ((nb h.1 h.2).1 ≠ r ∧ (nb h.1 h.2).2 = up (nb h.1 h.2).1)

/-- A certificate. -/
structure Cert (r : C) (up : C → Fin 4) (rk : C → Fin 4 → ℕ) : Prop where
  inv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s)
  orient : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → (s.1 < 2 ↔ ¬ (nb c s).2.1 < 2)
  mem : r ∈ P
  upIn : ∀ c ∈ P, c ≠ r → (nb c (up c)).1 ∈ P
  reach : ∀ c ∈ P, ∃ n, (fun c => (nb c (up c)).1)^[n] c = r
  bd : ∃ c ∈ P, ∃ s, (nb c s).1 ∉ P
  peel : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → Tree nb r up (c, s) ∨
    ∃ h n, (h = (c, s) ∨ h = nb c s) ∧ Loop nb P h n ∧ ∀ i, 0 < i → i < n →
      Tree nb r up ((st nb)^[i] h) ∨ rk ((st nb)^[i] h).1 ((st nb)^[i] h).2 < rk c s

/-- Indicator of the vertex of a step. -/
def one (g : C × Fin 4) (c : C) (a : Fin 4) : ℂ := if g = (c, a - 1) then 1 else 0

variable {nb P}

theorem st_eq (hinv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s))
    {g : C × Fin 4} (hg : Ins nb P g) {c : C} {s : Fin 4} (hc : c ∈ P) (hs : (nb c s).1 ∈ P) :
    st nb g = ((nb c s).1, (nb c s).2 - 1) ↔ g = (c, s) := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 : (nb g.1 g.2).1 = (nb c s).1 := (congrArg Prod.fst h :)
  have h2 : (nb g.1 g.2).2 - 1 = (nb c s).2 - 1 := (congrArg Prod.snd h :)
  have h' : nb g.1 g.2 = nb c s := Prod.ext h1 (sub_left_injective h2)
  rw [← hinv _ hc s hs, ← h', hinv _ hg.1 _ hg.2]

theorem one_st (hinv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s))
    {g : C × Fin 4} (hg : Ins nb P g) {c : C} {s : Fin 4} (hc : c ∈ P) (hs : (nb c s).1 ∈ P) :
    one (st nb g) (nb c s).1 (nb c s).2 = one g c (s + 1) := by
  simp only [one, add_sub_cancel_right, st_eq hinv hg hc hs]

theorem one_out {g : C × Fin 4} (hg : Ins nb P g) {c : C} {s : Fin 4} (hs : (nb c s).1 ∉ P) :
    one g c (s + 1) = 0 := by
  simp only [one, add_sub_cancel_right]
  exact ite_eq_right fun (e : g = (c, s)) => by subst e; exact hs hg.2

theorem one_out' (hinv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s))
    {g : C × Fin 4} (hg : Ins nb P g) {c : C} {s : Fin 4} (hs : (nb c s).1 ∉ P) :
    one (st nb g) c s = 0 := by
  refine ite_eq_right fun (e : st nb g = (c, s - 1)) => hs ?_
  have h1 : (nb g.1 g.2).1 = c := (congrArg Prod.fst e :)
  have h2 : (nb g.1 g.2).2 - 1 = s - 1 := (congrArg Prod.snd e :)
  have h' : nb g.1 g.2 = (c, s) := Prod.ext h1 (sub_left_injective h2)
  have := hinv _ hg.1 _ hg.2
  rw [h'] at this
  rw [this]; exact hg.1

theorem circ_one (κ : C → Fin 4 → ℂ) {g : C × Fin 4} (hg : g.1 ∈ P) :
    circ P κ (one g) = κ g.1 g.2 - κ g.1 (g.2 + 1) := by
  obtain ⟨c, s⟩ := g
  have e : ∀ (c' : C) (s' : Fin 4), sgn s' * κ c' s' *
      (one (c, s) c' (sideHi s') - one (c, s) c' (sideLo s')) =
      (if c' = c ∧ s' = s then κ c s else 0) - (if c' = c ∧ s' = s + 1 then κ c (s + 1) else 0) := by
    intro c' s'
    rw [sgn_diff, mul_sub]
    congr 1
    · by_cases h : c' = c ∧ s' = s
      · obtain ⟨rfl, rfl⟩ := h; simp [one]
      · rw [ite_eq_right h, one, ite_eq_right, mul_zero]
        rintro ⟨⟩; exact h ⟨rfl, by simp⟩
    · by_cases h : c' = c ∧ s' = s + 1
      · obtain ⟨rfl, rfl⟩ := h; simp [one]
      · rw [ite_eq_right h, one, ite_eq_right, mul_zero]
        intro e
        simp only [Prod.mk.injEq, eq_sub_iff_add_eq] at e
        exact h ⟨e.1.symm, e.2.symm⟩
  simp only [circ, e, Finset.sum_sub_distrib, ite_and]
  simp [hg]

/-- Sums of `circ` over a family. -/
theorem circ_sum (κ : C → Fin 4 → ℂ) (n : ℕ) (v : ℕ → C → Fin 4 → ℂ) :
    circ P κ (fun c a => ∑ i ∈ Finset.range n, v i c a) =
      ∑ i ∈ Finset.range n, circ P κ (v i) := by
  simp only [circ, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n)]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Antisymmetric jumps with vanishing circulation sum to zero around a loop. -/
theorem Loop.sum_eq_zero
    (hinv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s))
    (hor : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → (s.1 < 2 ↔ ¬ (nb c s).2.1 < 2))
    {κ : C → Fin 4 → ℂ}
    (hκ : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → κ (nb c s).1 (nb c s).2 = -κ c s)
    (hv : ∀ v, VMatch0 nb P v → circ P κ v = 0)
    {h : C × Fin 4} {n : ℕ} (L : Loop nb P h n) :
    ∑ i ∈ Finset.range n, κ ((st nb)^[i] h).1 ((st nb)^[i] h).2 = 0 := by
  obtain ⟨-, hn, hi⟩ := L
  let w : ℕ → C × Fin 4 := fun i => (st nb)^[i] h
  have ws : ∀ i, w (i + 1) = st nb (w i) := fun i => iterate_succ_apply' _ _ _
  have sh : ∀ f : C × Fin 4 → ℂ, ∑ i ∈ Finset.range n, f (st nb (w i)) =
      ∑ i ∈ Finset.range n, f (w i) := fun f => by
    simp only [← ws]
    exact shift_sum (fun i => f (w i)) n (by simp [w, hn])
  let v : C → Fin 4 → ℂ := fun c a => ∑ i ∈ Finset.range n, one (w i) c a
  have key : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → v c (s + 1) = v (nb c s).1 (nb c s).2 := by
    intro c hc s hs
    simp only [v]
    rw [← sh fun g => one g (nb c s).1 (nb c s).2]
    exact Finset.sum_congr rfl fun i hi' =>
      (one_st hinv (hi i (Finset.mem_range.1 hi')) hc hs).symm
  have hV : VMatch0 nb P v := by
    refine ⟨fun c hc s hs => (match_iff _ _ _ _ (hor c hc s hs)).2 ⟨key c hc s hs, ?_⟩,
      fun c hc s hs => ⟨?_, ?_⟩⟩
    · have := key _ hs _ (by rw [hinv c hc s hs]; exact hc)
      rw [hinv c hc s hs] at this
      exact this.symm
    all_goals
      have a : v c (s + 1) = 0 :=
        Finset.sum_eq_zero fun i hi' => one_out (hi i (Finset.mem_range.1 hi')) hs
      have b : v c s = 0 := by
        simp only [v]
        rw [← sh fun g => one g c s]
        exact Finset.sum_eq_zero fun i hi' => one_out' hinv (hi i (Finset.mem_range.1 hi')) hs
    · fin_cases s <;> simp [sideLo] <;> assumption
    · fin_cases s <;> simp [sideHi] <;> assumption
  have := hv v hV
  rw [circ_sum] at this
  have e : ∀ i ∈ Finset.range n, circ P κ (one (st nb (w i))) =
      κ (st nb (w i)).1 (st nb (w i)).2 + κ (w i).1 (w i).2 := by
    intro i hi'
    have hg := hi i (Finset.mem_range.1 hi')
    rw [circ_one κ (g := st nb (w i)) hg.2]
    simp only [st, sub_add_cancel]
    rw [hκ _ hg.1 _ hg.2, sub_neg_eq_add]
  rw [← sh fun g => circ P κ (one g), Finset.sum_congr rfl e, Finset.sum_add_distrib,
    sh fun g => κ g.1 g.2, ← two_mul] at this
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- Potential along the tree. -/
def pot (nb : Nbr C) (r : C) (up : C → Fin 4) (κ : C → Fin 4 → ℂ) : ℕ → C → ℂ
  | 0, _ => 0
  | n + 1, c => if c = r then 0 else κ c (up c) + pot nb r up κ n (nb c (up c)).1

theorem pot_stable {r : C} {up : C → Fin 4} (κ : C → Fin 4 → ℂ) :
    ∀ n m c, (fun c => (nb c (up c)).1)^[n] c = r → n ≤ m →
      pot nb r up κ m c = pot nb r up κ n c := by
  intro n
  induction n with
  | zero =>
    rintro (_ | m) c h -
    · rfl
    · simp only [iterate_zero, id] at h; simp [pot, h]
  | succ n ih =>
    rintro (_ | m) c h hle
    · omega
    · rw [iterate_succ_apply] at h
      simp only [pot, ih m _ h (by omega)]

variable {r : C} {up : C → Fin 4} {rk : C → Fin 4 → ℕ}

/-- Induction along the tree. -/
theorem Cert.ind (K : Cert nb P r up rk) (Q : C → Prop) (h0 : Q r)
    (hs : ∀ c ∈ P, c ≠ r → Q (nb c (up c)).1 → Q c) : ∀ c ∈ P, Q c := by
  intro c hc
  obtain ⟨n, hn⟩ := K.reach c hc
  induction n generalizing c with
  | zero => simp only [iterate_zero, id] at hn; exact hn ▸ h0
  | succ n ih =>
    by_cases e : c = r
    · exact e ▸ h0
    · exact hs c hc e (ih _ (K.upIn c hc e) hn)

theorem Cert.good (K : Cert nb P r up rk) : Good nb P where
  inv := K.inv
  orient := K.orient
  conn z hz c hc c' hc' := by
    have : ∀ c ∈ P, z c = z r := K.ind (fun c => z c = z r) rfl
      fun c hc e ih => (hz c hc _ (K.upIn c hc e)).trans ih
    rw [this c hc, this c' hc']
  bdry Q hb hs := by
    obtain ⟨b, hbP, s, hbs⟩ := K.bd
    have : ∀ n c, c ∈ P → (fun c => (nb c (up c)).1)^[n] c = r → Q c → Q r := by
      intro n
      induction n with
      | zero => intro c _ h; simp only [iterate_zero, id] at h; exact h ▸ id
      | succ n ih =>
        intro c hc h hq
        by_cases e : c = r
        · exact e ▸ hq
        · exact ih _ (K.upIn c hc e) h (hs c hc _ (K.upIn c hc e) hq)
    obtain ⟨n, hn⟩ := K.reach b hbP
    refine K.ind Q (this n b hbP hn (hb b hbP s hbs)) fun c hc e hq => ?_
    have := K.inv c hc _ (K.upIn c hc e)
    have h2 := hs _ (K.upIn c hc e) (nb c (up c)).2 (by rw [this]; exact hc) hq
    rwa [this] at h2
  flat κ hκ hv := by
    classical
    let z : C → ℂ := fun c =>
      if h : ∃ n, (fun c => (nb c (up c)).1)^[n] c = r then pot nb r up κ (Nat.find h) c else 0
    have hz : ∀ c n, (fun c => (nb c (up c)).1)^[n] c = r → z c = pot nb r up κ n c := by
      intro c n hn
      have h : ∃ n, (fun c => (nb c (up c)).1)^[n] c = r := ⟨n, hn⟩
      simp only [z, dite_eq_left h]
      exact (pot_stable κ _ n c (Nat.find_spec h) (Nat.find_min' h hn)).symm
    let e : C × Fin 4 → ℂ := fun h => κ h.1 h.2 - (z h.1 - z (nb h.1 h.2).1)
    have he : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → e (nb c s) = -e (c, s) := by
      intro c hc s hs
      simp only [e, K.inv c hc s hs, hκ c hc s hs]; ring
    have hup : ∀ c ∈ P, c ≠ r → e (c, up c) = 0 := by
      intro c hc hne
      obtain ⟨n, hn⟩ := K.reach _ (K.upIn c hc hne)
      simp only [e]
      rw [hz _ n hn, hz c (n + 1) hn]
      simp [pot, hne]
    have htr : ∀ h, Ins nb P h → Tree nb r up h → e h = 0 := by
      rintro ⟨c, s⟩ ⟨hc, hs⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only at *
      · rw [h2]; exact hup c hc h1
      · have := hup _ hs h1
        rw [← h2, Prod.mk.eta, he c hc s hs] at this
        exact neg_eq_zero.1 this
    have hloop : ∀ h n, Loop nb P h n → (∀ i, 0 < i → i < n → e ((st nb)^[i] h) = 0) →
        e h = 0 := by
      intro h n L hi
      have s1 := L.sum_eq_zero K.inv K.orient hκ hv
      have s2 := shift_sum (fun i => z ((st nb)^[i] h).1) n (by simp [L.2.1])
      simp only [iterate_succ_apply'] at s2
      have s3 : ∑ i ∈ Finset.range n, e ((st nb)^[i] h) = 0 := by
        simp only [e, Finset.sum_sub_distrib, s1]
        simp only [st] at s2
        rw [s2, sub_self, sub_zero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero L.1.ne'
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi' =>
        hi (i + 1) (by omega) (by simp at hi'; omega)] at s3
      simpa using s3
    have all : ∀ k c, c ∈ P → ∀ s, (nb c s).1 ∈ P → rk c s = k → e (c, s) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rintro c hc s hs rfl
        rcases K.peel c hc s hs with ht | ⟨h, n, hh, L, hi⟩
        · exact htr _ ⟨hc, hs⟩ ht
        have h0 := hloop h n L fun i i0 i1 => by
          have hg := L.2.2 i i1
          exact (hi i i0 i1).elim (htr _ hg) fun lt => ih _ lt _ hg.1 _ hg.2 rfl
        rcases hh with rfl | rfl
        · exact h0
        · rwa [he c hc s hs, neg_eq_zero] at h0
    exact ⟨z, fun c hc s hs => sub_eq_zero.1 (all _ c hc s hs rfl)⟩

end

end GapLabelling.Shared.Peel
end
end
