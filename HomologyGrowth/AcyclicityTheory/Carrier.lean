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

public import HomologyGrowth.AcyclicityTheory.Attach

@[expose] public section

/-!
# Acyclic carriers and barycentric subdivision
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical Finsupp

variable {α β γ : Type*}

/-- Linear extension of a map on simplices. -/
def ext' (f : Finset α → Ch β) : Ch α →ₗ[ℤ] Ch β := Finsupp.linearCombination ℤ f

@[simp] theorem ext'_single (f : Finset α → Ch β) (s : Finset α) (a : ℤ) :
    ext' f (single s a) = a • f s := by simp [ext']

theorem ext'_congr {P : Finset α → Prop} {c : Ch α} (h : Supp P c) {f g : Finset α → Ch β}
    (hfg : ∀ s, P s → f s = g s) : ext' f c = ext' g c := by
  refine h.ind (motive := fun c => ext' f c = ext' g c) (by simp) (fun c d hc hd => by simp [hc, hd]) ?_
  intro s a hs; simp [hfg s hs]

theorem Supp.ext' {P : Finset α → Prop} {Q : Finset β → Prop} {c : Ch α} (h : Supp P c)
    (f : Finset α → Ch β) (hf : ∀ s, P s → Supp Q (f s)) : Supp Q (AcyclicityTheory.ext' f c) := by
  unfold AcyclicityTheory.ext'; rw [Finsupp.linearCombination_apply]
  exact Supp.sum _ _ fun s hs => (hf s (h s hs)).smul _

/-- A chosen filling of a cycle. -/
def fill [Orient β] (L : Finset β → Prop) (n : ℕ) (z : Ch β) : Ch β :=
  if h : ∃ e, IsCh L (n + 1) e ∧ bd e = z then h.choose else 0

theorem fill_spec [Orient β] {L : Finset β → Prop} {n k : ℕ} {z : Ch β} (hL : Acyc L k) (hn : n < k)
    (hz : IsCh L n z) (hd : bd z = 0) : IsCh L (n + 1) (fill L n z) ∧ bd (fill L n z) = z := by
  have h := hL n hn z hz hd
  unfold fill; rw [dite_eq_left h]; exact h.choose_spec

/-- Build a map on simplices degree by degree. -/
def byDeg (f0 : Ch β) (step : (Finset α → Ch β) → Finset α → Ch β) : ℕ → Finset α → Ch β
  | 0 => fun s => if s = ∅ then f0 else 0
  | n + 1 => fun s => if s.card = n + 1 then step (byDeg f0 step n) s else byDeg f0 step n s

theorem byDeg_stable (f0 : Ch β) (step : (Finset α → Ch β) → Finset α → Ch β) {s : Finset α} {n m : ℕ}
    (h : s.card ≤ n) (hm : n ≤ m) : byDeg f0 step m s = byDeg f0 step n s := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp only [byDeg]; rw [ite_eq_right (by omega), ih]

def rec' (f0 : Ch β) (step : (Finset α → Ch β) → Finset α → Ch β) (s : Finset α) : Ch β :=
  byDeg f0 step s.card s

theorem rec'_empty (f0 : Ch β) (step : (Finset α → Ch β) → Finset α → Ch β) : rec' f0 step ∅ = f0 := by
  simp [rec', byDeg]

theorem rec'_eq (f0 : Ch β) (step : (Finset α → Ch β) → Finset α → Ch β) {s : Finset α} {n : ℕ}
    (hs : s.card = n + 1) : rec' f0 step s = step (byDeg f0 step n) s := by
  unfold rec'; rw [hs]; simp only [byDeg]; rw [ite_eq_left hs]

section
variable [Orient α] [Orient β]

theorem supp_bd_single {A : Finset α → Prop} (hA : IsCplx A) {s : Finset α} (hs : A s) {n : ℕ}
    (hn : s.card = n + 1) : Supp (fun t => A t ∧ t.card = n ∧ t ⊆ s) (bd (single s 1)) :=
  (Supp.single (P := (· = s)) rfl 1).bd fun t ht x hx => by
    subst ht; exact ⟨hA.sub _ _ hs (Finset.erase_subset _ _), by rw [Finset.card_erase_of_mem hx, hn]; rfl,
      Finset.erase_subset _ _⟩

theorem ext'_byDeg (f0 : Ch β)
    (step : (Finset α → Ch β) → Finset α → Ch β) {s : Finset α} {n : ℕ} (hn : s.card = n + 1) :
    ext' (byDeg f0 step n) (bd (single s 1)) = ext' (rec' f0 step) (bd (single s 1)) :=
  ext'_congr (P := fun t => t.card = n) ((Supp.single (P := (· = s)) rfl 1).bd fun t ht x hx => by
    subst ht; rw [Finset.card_erase_of_mem hx, hn]; rfl) fun t ht => by rw [rec', ht]

theorem ext'_ext' (f : Finset α → Ch β) (g : Finset β → Ch γ) (c : Ch α) :
    ext' g (ext' f c) = ext' (fun s => ext' g (f s)) c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs s a => simp

theorem ext'_id (c : Ch α) : ext' (fun s => single s 1) c = c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs s a => simp

/-- An acyclic carrier from `A` to `B` for simplices with at most `N` vertices. -/
structure Carrier (A : Finset α → Prop) (B : Finset β → Prop) (Φ : Finset α → Finset β → Prop) (N : ℕ) :
    Prop where
  src : IsCplx A
  sub : ∀ s t, A s → Φ s t → B t
  mono : ∀ s s' t, A s → s' ⊆ s → Φ s' t → Φ s t
  acyc : ∀ s, A s → s.Nonempty → Acyc (Φ s) N

/-- `f` is a chain map carried by `Φ` in degrees up to `N`. -/
structure Carried (A : Finset α → Prop) (Φ : Finset α → Finset β → Prop) (N : ℕ) (f : Finset α → Ch β) :
    Prop where
  empty : f ∅ = single ∅ 1
  supp : ∀ s, A s → s.card ≤ N → IsCh (Φ s) s.card (f s)
  comm : ∀ s, A s → s.card ≤ N → bd (f s) = ext' f (bd (single s 1))

theorem isCh_empty {L : Finset β → Prop} (h : L ∅) : IsCh L 0 (single ∅ 1) := Supp.single ⟨h, rfl⟩ 1

theorem bd_empty : bd (single (∅ : Finset α) 1) = 0 := by simp [bd1]

theorem Carried.ext_supp {A : Finset α → Prop} {Φ : Finset α → Finset β → Prop} {N : ℕ} {f : Finset α → Ch β}
    (hf : Carried A Φ N f) {P : Finset α → Prop} {L : Finset β → Prop} {n : ℕ} {c : Ch α}
    (hc : Supp P c) (hn : n ≤ N) (hP : ∀ s, P s → A s ∧ s.card = n ∧ ∀ t, Φ s t → L t) :
    IsCh L n (ext' f c) :=
  Supp.ext' hc f fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hP s hs
    have := hf.supp s h1 (h2 ▸ hn); rw [h2] at this
    exact Supp.mono this fun t ht => ⟨h3 t ht.1, ht.2⟩

theorem Carried.ext_comm {A : Finset α → Prop} {Φ : Finset α → Finset β → Prop} {N : ℕ} {f : Finset α → Ch β}
    (hf : Carried A Φ N f) {P : Finset α → Prop} {c : Ch α}
    (hc : Supp P c) (hP : ∀ s, P s → A s ∧ s.card ≤ N) : bd (ext' f c) = ext' f (bd c) := by
  refine hc.ind (motive := fun c => bd (ext' f c) = ext' f (bd c)) (by simp)
    (fun c d hc hd => by simp [hc, hd]) ?_
  intro s a hs
  have e : (single s a : Ch α) = a • single s 1 := by simp
  rw [e, map_smul, map_smul, map_smul, map_smul, ext'_single, one_smul, hf.comm s (hP s hs).1 (hP s hs).2]

/-- Existence of a carried chain map. -/
theorem Carrier.exists_map {A : Finset α → Prop} {B : Finset β → Prop} {Φ : Finset α → Finset β → Prop}
    {N : ℕ} (hΦ : Carrier A B Φ N) (h0 : Φ ∅ ∅) : ∃ f, Carried A Φ N f := by
  let step : (Finset α → Ch β) → Finset α → Ch β := fun g s => fill (Φ s) (s.card - 1) (ext' g (bd (single s 1)))
  let f := rec' (single ∅ 1) step
  have key : ∀ n, n ≤ N → Carried A Φ n f := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rec'_empty _ _, fun s hs hn => ?_, fun s hs hn => ?_⟩
      · obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
        simp only [f, rec'_empty]; exact isCh_empty h0
      · obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
        simp only [f, rec'_empty, bd_empty, map_zero]
    | succ n ih =>
      intro hN
      have ih := ih (by omega)
      have main : ∀ s, A s → s.card = n + 1 → IsCh (Φ s) s.card (f s) ∧ bd (f s) = ext' f (bd (single s 1)) := by
        intro s hs hn
        have hb := supp_bd_single hΦ.src hs hn
        have hz : IsCh (Φ s) n (ext' f (bd (single s 1))) :=
          ih.ext_supp hb le_rfl fun t ht => ⟨ht.1, ht.2.1, fun u => hΦ.mono s t u hs ht.2.2⟩
        have hd : bd (ext' f (bd (single s 1))) = 0 := by
          rw [ih.ext_comm hb fun t ht => ⟨ht.1, ht.2.1.le⟩, bd_bd, map_zero]
        have := fill_spec (hΦ.acyc s hs (Finset.card_pos.1 (by omega))) (by omega) hz hd
        have e : f s = fill (Φ s) n (ext' f (bd (single s 1))) := by
          simp only [f]; rw [rec'_eq _ _ hn]; simp only [step, hn, Nat.add_sub_cancel]
          rw [ext'_byDeg _ _ hn]
        rw [e, hn]; exact this
      refine ⟨ih.empty, fun s hs hn => ?_, fun s hs hn => ?_⟩
      · rcases Nat.lt_or_ge s.card (n + 1) with h | h
        · exact ih.supp s hs (by omega)
        · exact (main s hs (by omega)).1
      · rcases Nat.lt_or_ge s.card (n + 1) with h | h
        · exact ih.comm s hs (by omega)
        · exact (main s hs (by omega)).2
  exact ⟨f, key N le_rfl⟩

/-- Two carried chain maps are homotopic. -/
theorem Carrier.exists_htpy {A : Finset α → Prop} {B : Finset β → Prop} {Φ : Finset α → Finset β → Prop}
    {N : ℕ} (hΦ : Carrier A B Φ (N + 1)) {f g : Finset α → Ch β} (hf : Carried A Φ N f) (hg : Carried A Φ N g) :
    ∃ H : Finset α → Ch β, (∀ s, A s → s.card ≤ N → IsCh (Φ s) (s.card + 1) (H s)) ∧
      ∀ s, A s → s.card ≤ N → bd (H s) + ext' H (bd (single s 1)) = g s - f s := by
  let step : (Finset α → Ch β) → Finset α → Ch β := fun H s =>
    fill (Φ s) s.card (g s - f s - ext' H (bd (single s 1)))
  let H := rec' 0 step
  have key : ∀ n, n ≤ N → ∀ s, A s → s.card ≤ n →
      IsCh (Φ s) (s.card + 1) (H s) ∧ bd (H s) + ext' H (bd (single s 1)) = g s - f s := by
    intro n
    induction n with
    | zero =>
      intro _ s hs hn
      obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
      simp only [H, rec'_empty, bd_empty, map_zero, hf.empty, hg.empty]
      exact ⟨Supp.zero, by simp⟩
    | succ n ih =>
      intro hN s hs hn
      have ih := ih (by omega)
      rcases Nat.lt_or_ge s.card (n + 1) with h | h
      · exact ih s hs (by omega)
      have hn : s.card = n + 1 := by omega
      have hb := supp_bd_single hΦ.src hs hn
      have hmono : ∀ t, A t ∧ t.card = n ∧ t ⊆ s → A t ∧ t.card = n ∧ ∀ u, Φ t u → Φ s u :=
        fun t ht => ⟨ht.1, ht.2.1, fun u => hΦ.mono s t u hs ht.2.2⟩
      have hHs : IsCh (Φ s) (n + 1) (ext' H (bd (single s 1))) :=
        Supp.ext' hb H fun t ht => by
          have := (ih t ht.1 ht.2.1.le).1; rw [ht.2.1] at this
          exact Supp.mono this fun u hu => ⟨hΦ.mono s t u hs ht.2.2 hu.1, hu.2⟩
      have hHc : bd (ext' H (bd (single s 1))) + ext' H (bd (bd (single s 1))) =
          ext' g (bd (single s 1)) - ext' f (bd (single s 1)) := by
        refine hb.ind (motive := fun c => bd (ext' H c) + ext' H (bd c) = ext' g c - ext' f c) (by simp)
          (fun c d hc hd => by simp only [map_add]; rw [add_add_add_comm, hc, hd]; abel) ?_
        intro t a ht
        have e : (single t a : Ch α) = a • single t 1 := by simp
        simp only [e, map_smul, ← smul_add, ← smul_sub, ext'_single, one_smul]
        rw [(ih t ht.1 ht.2.1.le).2]
      rw [bd_bd, map_zero, add_zero] at hHc
      have hfs := hf.supp s hs (by omega); have hgs := hg.supp s hs (by omega)
      rw [hn] at hfs hgs
      have hz : IsCh (Φ s) (n + 1) (g s - f s - ext' H (bd (single s 1))) := (Supp.sub hgs hfs).sub hHs
      have hd : bd (g s - f s - ext' H (bd (single s 1))) = 0 := by
        rw [map_sub, map_sub, hHc, hf.comm s hs (by omega), hg.comm s hs (by omega), sub_self]
      have := fill_spec (hΦ.acyc s hs (Finset.card_pos.1 (by omega))) (by omega) hz hd
      have e : H s = fill (Φ s) (n + 1) (g s - f s - ext' H (bd (single s 1))) := by
        simp only [H]; rw [rec'_eq _ _ hn]; simp only [step, hn]
        rw [ext'_byDeg _ _ hn]
      rw [e, hn, this.2]; exact ⟨this.1, by abel⟩
  exact ⟨H, fun s hs hn => (key N le_rfl s hs hn).1, fun s hs hn => (key N le_rfl s hs hn).2⟩

/-- Transfer of acyclicity along carried maps. -/
theorem acyc_of_carrier {A : Finset α → Prop} {B : Finset β → Prop}
    {Φ : Finset α → Finset β → Prop} {Ψ : Finset β → Finset α → Prop} {Θ : Finset α → Finset α → Prop}
    {k : ℕ} (hΦ : Carrier A B Φ k) (hΦ0 : Φ ∅ ∅) (hΨ : Carrier B A Ψ k) (hΨ0 : Ψ ∅ ∅)
    (hΘ : Carrier A A Θ (k + 1)) (hΘ1 : ∀ s, A s → Θ s s)
    (hΘ2 : ∀ s t u, A s → Φ s t → Ψ t u → Θ s u) (hB : Acyc B k) : Acyc A k := by
  obtain ⟨f, hf⟩ := hΦ.exists_map hΦ0
  obtain ⟨g, hg⟩ := hΨ.exists_map hΨ0
  have hgf : Carried A Θ k fun s => ext' g (f s) := by
    refine ⟨by simp [hf.empty, hg.empty], fun s hs hn => ?_, fun s hs hn => ?_⟩
    · exact hg.ext_supp (hf.supp s hs hn) hn fun t ht => ⟨hΦ.sub s t hs ht.1, ht.2, fun u => hΘ2 s t u hs ht.1⟩
    · rw [hg.ext_comm (hf.supp s hs hn) fun t ht => ⟨hΦ.sub s t hs ht.1, ht.2 ▸ hn⟩, hf.comm s hs hn]
      exact ext'_ext' _ _ _
  have hid : Carried A Θ k fun s => single s 1 := by
    refine ⟨rfl, fun s hs _ => Supp.single ⟨hΘ1 s hs, rfl⟩ 1, fun s _ _ => ?_⟩
    rw [ext'_id]
  obtain ⟨H, hH, hHc⟩ := hΘ.exists_htpy hgf hid
  intro n hn c hc hd
  have hP : ∀ s, A s ∧ s.card = n → A s ∧ s.card ≤ k := fun s hs => ⟨hs.1, by omega⟩
  have hfc : IsCh B n (ext' f c) := hf.ext_supp hc hn.le fun s hs => ⟨hs.1, hs.2, fun u => hΦ.sub s u hs.1⟩
  obtain ⟨w, hw, hbw⟩ := hB n hn _ hfc (by rw [hf.ext_comm hc hP, hd, map_zero])
  refine ⟨ext' g w + ext' H c, Supp.add ?_ ?_, ?_⟩
  · exact hg.ext_supp hw (by omega) fun s hs => ⟨hs.1, hs.2, fun u => hΨ.sub s u hs.1⟩
  · exact Supp.ext' hc H fun s hs => by
      have := hH s hs.1 (hP s hs).2; rw [hs.2] at this
      exact Supp.mono this fun u hu => ⟨hΘ.sub s u hs.1 hu.1, hu.2⟩
  · have := hc.ind (motive := fun c => bd (ext' H c) + ext' H (bd c) = c - ext' g (ext' f c)) (by simp)
      (fun c d hc hd => by simp only [map_add]; rw [add_add_add_comm, hc, hd]; abel) ?_
    · rw [hd, map_zero, add_zero] at this
      rw [map_add, this, hg.ext_comm hw fun s hs => ⟨hs.1, by omega⟩, hbw]; abel
    · intro s a hs
      have e : (single s a : Ch α) = a • single s 1 := by simp
      simp only [e, map_smul, ← smul_add, ← smul_sub, ext'_single, one_smul]
      rw [hHc s hs.1 (hP s hs).2]

end

/-! ### Barycentric subdivision -/

/-- The nonempty faces of `K`. -/
def faces (K : Finset α → Prop) (σ : Finset α) : Prop := σ.Nonempty ∧ K σ

/-- Acyclicity passes to the barycentric subdivision. -/
theorem Acyc.subdiv [Orient α] {K : Finset α → Prop} (hK : IsCplx K) {k : ℕ} (h : Acyc K k) :
    PAcyc (faces K) k := by
  let _ : Orient (Finset α) := Orient.ofLT _
  let top : Finset (Finset α) → Finset α := fun c => c.sup id
  have htop : ∀ c, ordC (faces K) c → c.Nonempty → top c ∈ c := by
    intro c hc hne
    obtain ⟨σ, hσ, hmax⟩ := c.exists_max_image Finset.card hne
    have : top c = σ := le_antisymm (Finset.sup_le fun τ hτ => (hc.2 τ hτ σ hσ).elim id fun h' =>
      (Finset.eq_of_subset_of_card_le h' (hmax τ hτ)).ge) (Finset.le_sup (f := id) hσ)
    rwa [this]
  let below : Finset α → Finset (Finset α) → Prop := fun σ => ordC fun τ => τ.Nonempty ∧ τ ⊆ σ
  have hbelow : ∀ σ, σ.Nonempty → ∀ N, Acyc (below σ) N := fun σ hσ N =>
    pacyc_cone (v := σ) ⟨hσ, le_rfl⟩ (fun τ hτ => Or.inl hτ.2) N
  have hbelow_mono : ∀ σ σ' c, σ ⊆ σ' → below σ c → below σ' c := fun σ σ' c h hc =>
    ⟨fun τ hτ => ⟨(hc.1 τ hτ).1, (hc.1 τ hτ).2.trans h⟩, hc.2⟩
  have hA := isCplx_ordC (faces K)
  refine acyc_of_carrier (Φ := fun c t => t ⊆ top c) (Ψ := below) (Θ := fun c => below (top c))
    ⟨hA, ?_, fun c c' t _ h' ht => ht.trans (Finset.sup_mono h'), ?_⟩ (by simp)
    ⟨hK, fun σ c hσ hc => ⟨fun τ hτ => ⟨(hc.1 τ hτ).1, hK.sub _ _ hσ (hc.1 τ hτ).2⟩, hc.2⟩,
      fun σ σ' c _ h' => hbelow_mono σ' σ c h', fun σ _ hσ => hbelow σ hσ k⟩ (isCplx_ordC _).empty
    ⟨hA, ?_, fun c c' d _ h' => hbelow_mono _ _ d (Finset.sup_mono h'), ?_⟩ ?_ ?_ h
  · intro c t hc ht
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp [top] at ht; exact ht ▸ hK.empty
    · exact hK.sub _ _ (hc.1 _ (htop c hc hne)).2 ht
  · intro c hc hne
    obtain ⟨v, hv⟩ := (hc.1 _ (htop c hc hne)).1
    exact acyc_cone (K := fun t => t ⊆ top c) v (fun t ht => Finset.insert_subset hv ht) k
  · intro c d hc hd
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun τ hτ => ?_, hd.2⟩
      obtain ⟨h1, h2⟩ := hd.1 τ hτ
      simp [top] at h2; simp [h2] at h1
    · exact ⟨fun τ hτ => ⟨(hd.1 τ hτ).1, hK.sub _ _ (hc.1 _ (htop c hc hne)).2 (hd.1 τ hτ).2⟩, hd.2⟩
  · intro c hc hne
    exact hbelow _ (hc.1 _ (htop c hc hne)).1 _
  · intro c hc
    exact ⟨fun τ hτ => ⟨(hc.1 τ hτ).1, Finset.le_sup (f := id) hτ⟩, hc.2⟩
  · intro c t u _ ht hu
    exact hbelow_mono _ _ u ht hu

end
end AcyclicityTheory
