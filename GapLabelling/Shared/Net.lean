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

public import GapLabelling.Shared.Orbit

@[expose] public section

section
/-!
# Closed rotation systems in absolute coordinates and their Euler characteristic
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.openClassical false


/-- Translate a dart of a net. -/
def mvD {D : Type} (h : Lam) (d : D × Lam) : D × Lam := (d.1, d.2 + h)

@[simp] lemma mvD_fst {D : Type} (h : Lam) (d : D × Lam) : (mvD h d).1 = d.1 := rfl
@[simp] lemma mvD_snd {D : Type} (h : Lam) (d : D × Lam) : (mvD h d).2 = d.2 + h := rfl
lemma mvD_mvD {D : Type} (h k : Lam) (d : D × Lam) : mvD k (mvD h d) = mvD (h + k) d := by
  simp [mvD, add_assoc]
@[simp] lemma mvD_zero {D : Type} (d : D × Lam) : mvD 0 d = d := by simp [mvD]
lemma mvD_inj {D : Type} (h : Lam) : Injective (mvD (D := D) h) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e; simpa [mvD] using e

/-- An equivariant family of closed rotation systems with triangular faces, in which every
vertex cycle contains exactly two marked darts. -/
structure Net (D : Type) [DecidableEq D] where
  L : Pl → D × Lam → Prop
  nx : D × Lam → D × Lam
  tw : Pl → D × Lam → D × Lam
  B : D → Bool
  N : ℕ
  nx_L : ∀ p d, L p d → L p (nx d)
  tw_L : ∀ p d, L p d → L p (tw p d)
  tw_tw : ∀ p d, L p d → tw p (tw p d) = d
  tw_ne : ∀ p d, L p d → tw p d ≠ d
  nx3 : ∀ d, minimalPeriod nx d = 3
  cyc : ∀ p d, L p d → 0 < minimalPeriod (nx ∘ tw p) d ∧ minimalPeriod (nx ∘ tw p) d ≤ N ∧
    ((orb (nx ∘ tw p) (d)).filter fun e => B e.1 = true).card = 2
  L_mv : ∀ h p d, L (p + proj h) (mvD h d) ↔ L p d
  nx_mv : ∀ h d, nx (mvD h d) = mvD h (nx d)
  tw_mv : ∀ h p d, L p d → tw (p + proj h) (mvD h d) = mvD h (tw p d)
  loc_L : ∀ a, Loc fun p => L p (a, 0)
  bdd_L : ∀ a, Bdd fun p => L p (a, 0)
  loc_tw : ∀ a, LocOn (fun p => L p (a, 0)) fun p => tw p (a, 0)

namespace Net
variable {D : Type} [Fintype D] [DecidableEq D] (X : Net D)
open Classical

def rot (p : Pl) : D × Lam → D × Lam := X.nx ∘ X.tw p

lemma rot_L {p : Pl} {d : D × Lam} (h : X.L p d) : X.L p (X.rot p d) := X.nx_L _ _ (X.tw_L _ _ h)

lemma iter_L {p : Pl} {d : D × Lam} (h : X.L p d) (i : ℕ) : X.L p ((X.rot p)^[i] d) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [iterate_succ_apply']; exact X.rot_L ih

lemma iter_mv (h : Lam) {p : Pl} {d : D × Lam} (hd : X.L p d) (i : ℕ) :
    (X.rot (p + proj h))^[i] (mvD h d) = mvD h ((X.rot p)^[i] d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    change X.nx (X.tw _ _) = mvD h (X.nx (X.tw _ _))
    rw [X.tw_mv h p _ (X.iter_L hd i), X.nx_mv]

lemma per_mv (h : Lam) {p : Pl} {d : D × Lam} (hd : X.L p d) :
    minimalPeriod (X.rot (p + proj h)) (mvD h d) = minimalPeriod (X.rot p) d := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  change _ = _ ↔ _ = _
  rw [X.iter_mv h hd, (mvD_inj h).eq_iff]

lemma orb_mv (h : Lam) {p : Pl} {d : D × Lam} (hd : X.L p d) :
    orb (X.rot (p + proj h)) (mvD h d) = (orb (X.rot p) d).image (mvD h) := by
  rw [orb, orb, X.per_mv h hd, Finset.image_image]
  exact Finset.image_congr fun i _ => X.iter_mv h hd i

/-! ### The surface -/

def enc (d : D × Lam) : Dart (Fintype.card D) := (Fintype.equivFin D d.1, d.2)
def dec (d : Dart (Fintype.card D)) : D × Lam := ((Fintype.equivFin D).symm d.1, d.2)
@[simp] lemma dec_enc (d : D × Lam) : dec (enc d) = d := by simp [dec, enc]
@[simp] lemma enc_dec (d : Dart (Fintype.card D)) : enc (dec (D := D) d) = d := by simp [dec, enc]
lemma enc_inj : Injective (enc (D := D)) := fun a b e => by simpa using congrArg dec e

def st (t : Fin (Fintype.card D)) (p : Pl) : Option (Links (Fintype.card D)) :=
  if X.L p (dec (t, 0)) then some ⟨enc (X.nx (dec (t, 0))), enc (X.tw p (dec (t, 0)))⟩ else none

lemma linksAt_st (p : Pl) (d : D × Lam) : linksAt X.st p (enc d) =
    if X.L p d then some ⟨enc (X.nx d), enc (X.tw p d)⟩ else none := by
  obtain ⟨a, g⟩ := d
  have e0 : dec (D := D) (Fintype.equivFin D a, 0) = (a, 0) := dec_enc (a, 0)
  have em : mvD g (a, 0) = (a, g) := by simp [mvD]
  have hL := X.L_mv g (p - proj g) (a, 0)
  rw [sub_add_cancel, em] at hL
  change (X.st (Fintype.equivFin D a) (p - proj g)).map _ = _
  unfold st
  rw [e0]
  by_cases h : X.L (p - proj g) (a, 0)
  · rw [if_pos h, if_pos (hL.2 h)]
    have h1 := X.nx_mv g (a, 0)
    have h2 := X.tw_mv g _ _ h
    rw [em] at h1 h2
    rw [sub_add_cancel] at h2
    rw [h1, h2]; rfl
  · rw [if_neg h, if_neg (mt hL.1 h)]; rfl

lemma some_iff (p : Pl) (d : D × Lam) : (linksAt X.st p (enc d)).isSome ↔ X.L p d := by
  rw [linksAt_st]; split_ifs with h <;> simp [h]

lemma nextAt_st {p : Pl} {d : D × Lam} (h : X.L p d) : nextAt X.st p (enc d) = enc (X.nx d) := by
  simp [nextAt, linksAt_st, h]

lemma twinAt_st {p : Pl} {d : D × Lam} (h : X.L p d) : twinAt X.st p (enc d) = enc (X.tw p d) := by
  simp [twinAt, linksAt_st, h]

lemma nextAt_not {p : Pl} {d : D × Lam} (h : ¬ X.L p d) : nextAt X.st p (enc d) = enc d := by
  simp [nextAt, linksAt_st, h]

lemma twinAt_not {p : Pl} {d : D × Lam} (h : ¬ X.L p d) : twinAt X.st p (enc d) = enc d := by
  simp [twinAt, linksAt_st, h]

lemma iter_next {p : Pl} {d : D × Lam} (h : X.L p d) (i : ℕ) :
    X.L p (X.nx^[i] d) ∧ (nextAt X.st p)^[i] (enc d) = enc (X.nx^[i] d) := by
  induction i with
  | zero => exact ⟨h, rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.2, X.nextAt_st ih.1]
    exact ⟨X.nx_L _ _ ih.1, rfl⟩

lemma iter_rot {p : Pl} {d : D × Lam} (h : X.L p d) (i : ℕ) :
    (rotAt X.st p)^[i] (enc d) = enc ((X.rot p)^[i] d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, rotAt, X.twinAt_st (X.iter_L h i),
      X.nextAt_st (X.tw_L _ _ (X.iter_L h i))]; rfl

lemma per_next {p : Pl} {d : D × Lam} (h : X.L p d) :
    minimalPeriod (nextAt X.st p) (enc d) = 3 := by
  rw [← X.nx3 d]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  change _ = _ ↔ _ = _
  rw [(X.iter_next h n).2, enc_inj.eq_iff]

lemma per_rot {p : Pl} {d : D × Lam} (h : X.L p d) :
    minimalPeriod (rotAt X.st p) (enc d) = minimalPeriod (X.rot p) d := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  change _ = _ ↔ _ = _
  rw [X.iter_rot h n, enc_inj.eq_iff]

lemma loc_st (t : Fin (Fintype.card D)) : Loc (X.st t) := by
  have hL : Loc fun p => X.L p (dec (t, 0)) := X.loc_L _
  have hT : LocOn (fun p => X.L p (dec (t, 0))) fun p => X.tw p (dec (t, 0)) := X.loc_tw _
  exact (hT.map fun e => some (⟨enc (X.nx (dec (t, 0))), enc e⟩ : Links _)).toLoc hL none

lemma exists_enc (d : Dart (Fintype.card D)) : ∃ e : D × Lam, enc e = d := ⟨dec d, enc_dec d⟩

def surf : Surf off where
  n := Fintype.card D
  st := X.st
  bdd t := (X.bdd_L ((Fintype.equivFin D).symm t)).mono fun p hp => by
    unfold st at hp; split_ifs at hp with h
    · exact h
    · simp at hp
  cut t := X.loc_st t
  next_some p d h := by
    obtain ⟨e, rfl⟩ := exists_enc d
    rw [some_iff] at h; rw [X.nextAt_st h, some_iff]; exact X.nx_L _ _ h
  twin_some p d h := by
    obtain ⟨e, rfl⟩ := exists_enc d
    rw [some_iff] at h; rw [X.twinAt_st h, some_iff]; exact X.tw_L _ _ h
  twin_twin p d := by
    obtain ⟨e, rfl⟩ := exists_enc d
    by_cases h : X.L p e
    · rw [X.twinAt_st h, X.twinAt_st (X.tw_L _ _ h), X.tw_tw _ _ h]
    · rw [X.twinAt_not h, X.twinAt_not h]
  twin_ne p d h := by
    obtain ⟨e, rfl⟩ := exists_enc d
    rw [some_iff] at h; rw [X.twinAt_st h]; exact fun e' => X.tw_ne _ _ h (enc_inj e')
  N := X.N + 3
  next_per p d := by
    obtain ⟨e, rfl⟩ := exists_enc d
    by_cases h : X.L p e
    · refine ⟨3, by omega, by omega, ?_⟩
      rw [← X.per_next h]; exact iterate_minimalPeriod
    · exact ⟨1, by omega, by omega, X.nextAt_not h⟩
  rot_per p d := by
    obtain ⟨e, rfl⟩ := exists_enc d
    by_cases h : X.L p e
    · obtain ⟨h1, h2, -⟩ := X.cyc p e h
      refine ⟨_, h1, by omega, ?_⟩
      change (rotAt X.st p)^[minimalPeriod (X.rot p) e] _ = _
      rw [← X.per_rot h]; exact iterate_minimalPeriod
    · refine ⟨1, by omega, by omega, ?_⟩
      change nextAt X.st p (twinAt X.st p _) = _
      rw [X.twinAt_not h, X.nextAt_not h]

end Net
end GapLabelling.Shared
end
end
