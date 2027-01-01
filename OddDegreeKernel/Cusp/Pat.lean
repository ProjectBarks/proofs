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

public import OddDegreeKernel.Cusp.Skel
public import OddDegreeKernel.Cusp.Layer

/-! The pattern of a nonsingular symmetric matrix: an involution `p` describing how the
radicals of the leading blocks evolve. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix

variable {n : ℕ}

/-- The indices `I_k` of a basis of a complement of the radical of the leading `k`-block. -/
def Ix (n : ℕ) (p : ℕ → ℕ) (k : ℕ) : Finset (Fin n) := univ.filter fun i => i.1 < k ∧ p i < k

/-- `i` indexes a vector of the radical of the leading `k`-block. -/
def Op (p : ℕ → ℕ) (k : ℕ) (i : Fin n) : Prop := i.1 < k ∧ k ≤ p i

instance (p : ℕ → ℕ) (k : ℕ) (i : Fin n) : Decidable (Op p k i) := by unfold Op; infer_instance

lemma mem_Ix {p : ℕ → ℕ} {k : ℕ} {i : Fin n} : i ∈ Ix n p k ↔ i.1 < k ∧ p i < k := by
  simp [Ix]

lemma Op.not_mem {p : ℕ → ℕ} {k : ℕ} {i : Fin n} (h : Op p k i) : i ∉ Ix n p k := fun h' => by
  have := (mem_Ix.1 h').2; have := h.2; omega

lemma Ix_mono {p : ℕ → ℕ} {j k : ℕ} (h : j ≤ k) : Ix n p j ⊆ Ix n p k := fun i hi => by
  rw [mem_Ix] at hi ⊢; omega

noncomputable section

/-- The properties of the pattern `p` of `B` up to stage `K`. -/
structure Stage (B : Mx n ℚ) (K : ℕ) (p : ℕ → ℕ) : Prop where
  det : ∀ k ≤ K, (msk (Ix n p k) B).det ≠ 0
  supp : ∀ k ≤ K, ∀ o l : Fin n, Op p k o → o ≤ l → cf (Ix n p k) B o l = 0
  rad : ∀ k ≤ K, ∀ o l : Fin n, Op p k o → l.1 < k → res (Ix n p k) B o l = 0
  zero : ∀ l o : Fin n, l.1 < K → Op p l o → o.1 < p l → res (Ix n p l) B o l = 0
  piv : ∀ l : Fin n, l.1 < K → p l ≤ l → ∃ j : Fin n, j.1 ≤ p l ∧ B j l ≠ 0

/-- `p` is a pattern of `B`. -/
structure Pat (B : Mx n ℚ) (p : ℕ → ℕ) : Prop where
  invol : Invol n p
  stage : Stage B n p

variable {B : Mx n ℚ} {p q : ℕ → ℕ} {K : ℕ}

/-- `q` agrees with `p` on the indices closed before stage `K`. -/
def Agree (K : ℕ) (p q : ℕ → ℕ) : Prop := ∀ i, (p i < K ∧ q i = p i) ∨ (K ≤ p i ∧ (K ≤ q i ∨ K ≤ i))

lemma Agree.ix (h : Agree K p q) {k : ℕ} (hk : k ≤ K) : Ix n q k = Ix n p k := by
  ext i; rw [mem_Ix, mem_Ix]; have := h i; omega

lemma Agree.op (h : Agree K p q) {k : ℕ} (hk : k ≤ K) (i : Fin n) : Op q k i ↔ Op p k i := by
  unfold Op; have := h i; omega

lemma Stage.congr (hs : Stage B K p) (h : Agree K p q) : Stage B K q where
  det k hk := h.ix hk ▸ hs.det k hk
  supp k hk o l ho := by rw [h.ix hk]; exact hs.supp k hk o l ((h.op hk o).1 ho)
  rad k hk o l ho := by rw [h.ix hk]; exact hs.rad k hk o l ((h.op hk o).1 ho)
  zero l o hl ho hol := by
    rw [h.ix hl.le]
    refine hs.zero l o hl ((h.op hl.le o).1 ho) ?_
    have := h l; have := ho.1; omega
  piv l hl hle := by
    rcases h l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hle ⊢; exact hs.piv l hl hle
    · omega

/-- Extending a stage by one step. -/
lemma Stage.succ (hB : B.IsSymm) (hs : Stage B K q) (hK : K < n)
    (hdet : (msk (Ix n q (K + 1)) B).det ≠ 0)
    (hnew : ∀ o, Op q (K + 1) o → ∃ v : Fin n → ℚ,
      (∀ l, (l ∉ Ix n q (K + 1) ∨ o ≤ l) → v l = 0) ∧ ∀ l : Fin n, l.1 ≤ K → pr' B v l = B o l)
    (hz : ∀ o, Op q K o → o.1 < q K → res (Ix n q K) B o ⟨K, hK⟩ = 0)
    (hpiv : q K ≤ K → ∃ j : Fin n, j.1 ≤ q K ∧ B j ⟨K, hK⟩ ≠ 0) : Stage B (K + 1) q := by
  have hcf : ∀ o, Op q (K + 1) o → (∀ l, o ≤ l → cf (Ix n q (K + 1)) B o l = 0) ∧
      ∀ l : Fin n, l.1 ≤ K → res (Ix n q (K + 1)) B o l = 0 := by
    intro o ho
    obtain ⟨v, hv, hv'⟩ := hnew o ho
    unfold res
    rw [cf_eq hB hdet (fun l hl => hv l (Or.inl hl)) fun l hl => hv' l (by
      have := (mem_Ix.1 hl).1; omega)]
    exact ⟨fun l hl => hv l (Or.inr hl), fun l hl => by rw [hv' l hl, sub_self]⟩
  refine ⟨fun k hk => ?_, fun k hk o l ho => ?_, fun k hk o l ho hl => ?_, fun l o hl => ?_,
    fun l hl => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
    exacts [hs.det k (by omega), hdet]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
    exacts [hs.supp k (by omega) o l ho, (hcf o ho).1 l]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
    exacts [hs.rad k (by omega) o l ho hl, (hcf o ho).2 l (by omega)]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · exact hs.zero l o hl
    · obtain rfl : l = ⟨K, hK⟩ := Fin.ext hl
      exact hz o
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · exact hs.piv l hl
    · obtain rfl : l = ⟨K, hK⟩ := Fin.ext hl
      exact hpiv

/-- A nonzero residual needs a nonzero entry. -/
lemma exists_piv {I : Finset (Fin n)} {o k : Fin n} (hsupp : ∀ l, o < l → cf I B o l = 0)
    (h : res I B o k ≠ 0) : ∃ j : Fin n, j.1 ≤ o ∧ B j k ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ?_
  rw [res, hne o le_rfl, pr', sum_eq_zero, sub_zero]
  intro l _
  rcases le_or_gt l o with hl | hl
  · rw [hne l hl, mul_zero]
  · rw [hsupp l hl, zero_mul]

/-- Partial patterns: every index not closed before `K` has value `n`. -/
abbrev Part (n K : ℕ) (p : ℕ → ℕ) : Prop := ∀ i, (i < K ∧ p i < K ∧ p (p i) = i) ∨ p i = n

lemma exists_stage (hB : B.IsSymm) : ∀ K ≤ n, ∃ p, Part n K p ∧ Stage B K p := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨fun _ => n, fun _ => Or.inr rfl, fun k hk => ?_, fun k hk o l ho => ?_,
      fun k hk o l ho => ?_, fun l o hl => by omega, fun l hl => by omega⟩
    · have : Ix n (fun _ => n) k = ∅ := by ext i; rw [mem_Ix]; simp; omega
      rw [this, msk_empty]; simp
    · have := ho.1; omega
    · have := ho.1; omega
  | succ K ih =>
    intro hKn
    obtain ⟨p, hp, hs⟩ := ih (by omega)
    have hK : K < n := hKn
    let k : Fin n := ⟨K, hK⟩
    set I := Ix n p K with hIdef
    have hI : (msk I B).det ≠ 0 := hs.det K le_rfl
    have hpK : p K = n := (hp K).resolve_left (by omega)
    have hopen : ∀ o : Fin n, Op p K o → p o = n := fun o ho => (hp o).resolve_left fun h => by
      have := ho.2; omega
    have hkI : k ∉ I := fun h => lt_irrefl K (mem_Ix.1 h).1
    have hsupp : ∀ o : Fin n, Op p K o → ∀ l, (l ∉ I ∨ o ≤ l) → cf I B o l = 0 := fun o ho l h =>
      h.elim (cf_out hI o) (hs.supp K le_rfl o l ho)
    have hold : ∀ o : Fin n, Op p K o → ∀ l : Fin n, l.1 < K → pr' B (cf I B o) l = B o l :=
      fun o ho l hl => (sub_eq_zero.1 (hs.rad K le_rfl o l ho hl)).symm
    have hagree : ∀ q, (∀ i, p i < K → q i = p i) → (∀ i, p i = n → K ≤ q i ∨ K ≤ i) → Agree K p q := by
      intro q h1 h2 i
      rcases hp i with h | h
      · exact Or.inl ⟨h.2.1, h1 i h.2.1⟩
      · exact Or.inr ⟨by omega, h2 i h⟩
    by_cases hc : ∃ o : Fin n, Op p K o ∧ res I B o k ≠ 0
    · -- closing step
      let T := univ.filter fun o => Op p K o ∧ res I B o k ≠ 0
      have hT : T.Nonempty := by obtain ⟨o, ho⟩ := hc; exact ⟨o, mem_filter.2 ⟨mem_univ _, ho⟩⟩
      obtain ⟨mu, hmu, hmin⟩ : ∃ mu ∈ T, ∀ o ∈ T, mu ≤ o := ⟨T.min' hT, min'_mem _ _, fun o => min'_le _ o⟩
      obtain ⟨hmo, hmr⟩ := (mem_filter.1 hmu).2
      have hmk : mu < k := hmo.1
      have hmk' : mu.1 < K := hmo.1
      have hpm := hopen mu hmo
      obtain ⟨q, hqK, hqm, hq⟩ : ∃ q : ℕ → ℕ, q K = mu ∧ q mu = K ∧ ∀ i, i ≠ K → i ≠ mu → q i = p i :=
        ⟨fun i => if i = K then mu else if i = mu then K else p i, by simp, by simp [hmk'.ne],
          fun i h1 h2 => by simp [h1, h2]⟩
      have hag : Agree K p q := hagree q (fun i hi => hq i (by rintro rfl; omega) (by rintro rfl; omega))
        fun i hi => by
          by_cases h1 : i = K
          · rw [h1]; omega
          by_cases h2 : i = mu
          · rw [h2]; omega
          rw [hq i h1 h2]; omega
      have hIq : Ix n q (K + 1) = I ∪ {mu, k} := by
        ext i
        simp only [mem_union, mem_insert, mem_singleton, hIdef, mem_Ix, Fin.ext_iff, k]
        have hpi := hp i; have := i.2
        by_cases h1 : i.1 = K
        · rw [h1, hqK, hpK]; omega
        by_cases h2 : i.1 = mu
        · rw [h2, hqm, hpm]; omega
        rw [hq i h1 h2]; omega
      refine ⟨q, fun i => ?_, (hs.congr hag).succ hB hK ?_ ?_ ?_ ?_⟩
      · by_cases h1 : i = K
        · subst h1; left; rw [hqK, hqm]; omega
        by_cases h2 : i = mu
        · subst h2; left; rw [hqm, hqK]; omega
        rw [hq i h1 h2]
        rcases hp i with h | h
        · left; rw [hq _ (fun e => by rw [e] at h; omega) (fun e => by rw [e] at h; omega)]; omega
        · exact Or.inr h
      · rw [hIq, det_msk_pair hB hI hmk hmo.not_mem hkI (hs.rad K le_rfl mu mu hmo hmk')]
        simpa using ⟨hI, hmr⟩
      · intro o ho
        rw [hIq]
        have ho1 : o.1 ≠ K := fun h => by have := ho.2; rw [h, hqK] at this; omega
        have ho2 : o.1 ≠ mu := fun h => by have := ho.2; rw [h, hqm] at this; omega
        have ho' : Op p K o := ⟨by have := ho.1; omega, by
          have := ho.2; rw [hq o ho1 ho2] at this; omega⟩
        by_cases hlt : o < mu
        · have hz : res I B o k = 0 := by
            by_contra hz; exact absurd (hmin o (by simp [T, ho', hz])) (not_le.2 hlt)
          refine ⟨cf I B o, fun l hl => hsupp o ho' l (hl.imp_left fun h h' => h (mem_union_left _ h')),
            fun l hl => ?_⟩
          rcases Nat.lt_or_eq_of_le hl with hl | hl
          · exact hold o ho' l hl
          · obtain rfl : l = k := Fin.ext hl
            exact (sub_eq_zero.1 hz).symm
        · have hlt' : mu < o := lt_of_le_of_ne (not_lt.1 hlt) fun h => ho2 (congrArg Fin.val h).symm
          refine ⟨cf I B o + (res I B o k / res I B mu k) • (Pi.single mu 1 - cf I B mu),
            fun l hl => ?_, fun l hl => ?_⟩
          · have hlm : l ≠ mu := by
              rintro rfl
              rcases hl with hl | hl
              · exact hl (by simp)
              · exact absurd hlt' (not_lt.2 hl)
            have hl' : l ∉ I ∨ o ≤ l := hl.imp_left fun h h' => h (mem_union_left _ h')
            have hl'' : l ∉ I ∨ mu ≤ l := hl'.imp_right hlt'.le.trans
            simp [hsupp o ho' l hl', hsupp mu hmo l hl'', hlm]
          · have e : pr' B (Pi.single mu 1 - cf I B mu) l = res I B mu l := by
              rw [pr'_sub, pr'_single, res]
            rw [pr'_add, pr'_smul, e]
            rcases Nat.lt_or_eq_of_le hl with hl | hl
            · rw [hold o ho' l hl, hs.rad K le_rfl mu l hmo hl]; ring
            · obtain rfl : l = k := Fin.ext hl
              rw [div_mul_cancel₀ _ hmr, res]; ring
      · intro o ho hom
        rw [hag.ix le_rfl]
        rw [hqK] at hom
        by_contra hz
        exact absurd (hmin o (mem_filter.2 ⟨mem_univ _, (hag.op le_rfl o).1 ho, hz⟩))
          (not_le.2 hom)
      · intro _
        rw [hqK]
        exact exists_piv (fun l hl => hsupp mu hmo l (Or.inr hl.le)) hmr
    · push Not at hc
      have hkeep : ∀ o : Fin n, Op p K o → ∃ v : Fin n → ℚ,
          (∀ l, (l ∉ I ∨ o ≤ l) → v l = 0) ∧ ∀ l : Fin n, l.1 ≤ K → pr' B v l = B o l := by
        intro o ho
        refine ⟨cf I B o, hsupp o ho, fun l hl => ?_⟩
        rcases Nat.lt_or_eq_of_le hl with hl | hl
        · exact hold o ho l hl
        · obtain rfl : l = k := Fin.ext hl
          exact (sub_eq_zero.1 (hc o ho)).symm
      by_cases h0 : res I B k k = 0
      · -- open step
        have hIp : Ix n p (K + 1) = I := by
          ext i; simp only [hIdef, mem_Ix]; have hpi := hp i; omega
        refine ⟨p, fun i => (hp i).imp (fun h => ⟨by omega, by omega, h.2.2⟩) id,
          hs.succ hB hK (hIp ▸ hI) (fun o ho => ?_) (fun o ho _ => hc o ho) (by omega)⟩
        rw [hIp]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ho.1) with ho1 | ho1
        · exact hkeep o ⟨ho1, by have := ho.2; omega⟩
        · obtain rfl : o = k := Fin.ext ho1
          refine ⟨cf I B k, fun l hl => cf_out hI k (fun h' => hl.elim (fun h => h h') fun h => ?_),
            fun l hl => ?_⟩
          · have := (mem_Ix.1 h').1; have : K ≤ l.1 := h; omega
          rcases Nat.lt_or_eq_of_le hl with hl | hl
          · by_cases hlI : l ∈ I
            · exact pr'_cf hB hI k hlI
            · have hlo : Op p K l := ⟨hl, by rw [mem_Ix] at hlI; omega⟩
              have := hc l hlo
              rw [res_comm hB hI] at this
              exact (sub_eq_zero.1 this).symm
          · obtain rfl : l = k := Fin.ext hl
            exact (sub_eq_zero.1 h0).symm
      · -- single step
        obtain ⟨q, hqK, hq⟩ : ∃ q : ℕ → ℕ, q K = K ∧ ∀ i, i ≠ K → q i = p i :=
          ⟨fun i => if i = K then K else p i, by simp, fun i h1 => by simp [h1]⟩
        have hag : Agree K p q := hagree q (fun i hi => hq i (by rintro rfl; omega))
          fun i hi => by
            by_cases h1 : i = K
            · subst h1; omega
            rw [hq i h1]; omega
        have hIq : Ix n q (K + 1) = I ∪ {k} := by
          ext i
          simp only [mem_union, mem_singleton, hIdef, mem_Ix, Fin.ext_iff, k]
          have hpi := hp i
          by_cases h1 : i.1 = K
          · rw [h1, hqK, hpK]; omega
          rw [hq i h1]; omega
        refine ⟨q, fun i => ?_, (hs.congr hag).succ hB hK ?_ ?_ ?_ ?_⟩
        · by_cases h1 : i = K
          · subst h1; left; rw [hqK, hqK]; omega
          rw [hq i h1]
          rcases hp i with h | h
          · left; rw [hq _ (fun e => by rw [e] at h; omega)]; omega
          · exact Or.inr h
        · rw [hIq, det_msk_single hB hI hkI]; exact mul_ne_zero hI h0
        · intro o ho
          rw [hIq]
          have ho1 : o.1 ≠ K := fun h => by have := ho.2; rw [h, hqK] at this; omega
          obtain ⟨v, hv, hv'⟩ := hkeep o ⟨by have := ho.1; omega, by
            have := ho.2; rw [hq o ho1] at this; omega⟩
          exact ⟨v, fun l hl => hv l (hl.imp_left fun h h' => h (mem_union_left _ h')), hv'⟩
        · intro o ho _
          rw [hag.ix le_rfl]; exact hc o ((hag.op le_rfl o).1 ho)
        · intro _
          rw [hqK]
          exact exists_piv (o := k) (fun l hl => cf_out hI k fun h => by
            have := (mem_Ix.1 h).1; have : K < l.1 := hl; omega) h0

lemma Ix_full (hp : Invol n p) : Ix n p n = univ := by
  ext i; simp [mem_Ix, i.2, hp.lt i i.2]

theorem exists_pat (hB : B.IsSymm) (hd : B.det ≠ 0) : ∃ p, Pat B p := by
  obtain ⟨p, hp, hs⟩ := exists_stage hB n le_rfl
  have hcl : ∀ i < n, p i < n ∧ p (p i) = i := by
    intro i hi
    refine (hp i).elim (·.2) fun h => ?_
    have ho : Op p n ⟨i, hi⟩ := ⟨hi, h.ge⟩
    have hI := hs.det n le_rfl
    set v : Fin n → ℚ := Pi.single ⟨i, hi⟩ 1 - cf (Ix n p n) B ⟨i, hi⟩
    have hv : v ᵥ* B = 0 := by
      ext l
      have := hs.rad n le_rfl _ l ho l.2
      change pr' B v l = 0
      rw [pr'_sub, pr'_single]; exact this
    have := congrFun (eq_zero_of_vecMul_eq_zero hd hv) ⟨i, hi⟩
    simp [v, cf_out hI _ ho.not_mem] at this
  exact ⟨p, ⟨fun i hi => (hcl i hi).1, fun i hi => (hcl i hi).2⟩, hs⟩

end
end CountPart.Cusp
