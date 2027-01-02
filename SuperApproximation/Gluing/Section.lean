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

public import SuperApproximation.Gluing.Sections
public import SuperApproximation.Local.Setup
public import SuperApproximation.Gluing.Linear

/-!
# The quotient over a set of components and its section
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem')
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} {X : Cfg M}

/-! ### Deep subgroups -/

/-- `g` has depth at least `s` at `i`. -/
def At (i : X.I) (s : ℤ) (g : gen Ω) : Prop := _root_.Calculus.Ad.Cfg.lg i g ∈ (cp i).lat.F s

/-- `g` and `h` agree modulo depth `s` at `i`. -/
def Cg (i : X.I) (s : ℤ) (g h : gen Ω) : Prop := _root_.Calculus.Ad.Cfg.lg i g - _root_.Calculus.Ad.Cfg.lg i h ∈ (cp i).lat.F s

/-- Elements of depth `s` on `C`. -/
def dg (C : Finset X.I) (s : X.I → ℤ) : Subgroup (gen Ω) := X.S.deep C s

variable {C C' : Finset X.I} {s s' : X.I → ℤ} {g h : gen Ω} {i : X.I} {e e' : ℤ}

instance (C : Finset X.I) (s : X.I → ℤ) : (dg C s).Normal := ⟨fun _ hh g => conj_mem_deep g hh⟩

theorem dg_H (hg : g ∈ dg C s) : g ∈ X.S.H := hg.1

theorem dg_at (hg : g ∈ dg C s) (hi : i ∈ C) : At i (s i) g := F_le (hg.2 i hi) (le_max_left _ _)

theorem mem_dg (hg : g ∈ X.S.H) (h : ∀ i ∈ C, At i (s i) g) : g ∈ dg C s :=
  ⟨hg, fun i hi => by
    rcases le_total (s i) (X.S.a i) with h' | h'
    · rw [max_eq_right h']; exact lg_mem' hg i
    · rw [max_eq_left h']; exact h i hi⟩

theorem dg_le (hC : C' ⊆ C) (hs : ∀ i ∈ C', s' i ≤ s i) : dg C s ≤ dg C' s' := fun _ hg =>
  mem_dg (dg_H hg) fun i hi => F_le (dg_at hg (hC hi)) (hs i hi)

theorem At.le (h : At i e g) (he : e' ≤ e) : At i e' g := F_le h he

theorem at_base (hg : g ∈ X.S.H) (i : X.I) : At i (dp X.na i) g := lg_mem' hg i

theorem At.mul (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) (h1 : At i e g) (h2 : At i e h) :
    At i e (g * h) := dg_at (C := {i}) (s := fun _ => e)
  (mul_mem (mem_dg hg fun j hj => by rw [mem_singleton.1 hj]; exact h1)
    (mem_dg hh fun j hj => by rw [mem_singleton.1 hj]; exact h2)) (mem_singleton_self _)

theorem At.inv (hg : g ∈ X.S.H) (h1 : At i e g) : At i e g⁻¹ := by
  unfold At; rw [show _root_.Calculus.Ad.Cfg.lg i g⁻¹ = -_root_.Calculus.Ad.Cfg.lg i g from Sys.lg_inv (S := X.S) hg]; exact neg_mem h1

theorem lg_mul' (i : X.I) (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) :
    _root_.Calculus.Ad.Cfg.lg i (g * h) = _root_.Calculus.lmul (_root_.Calculus.Ad.Cfg.lg i g) (_root_.Calculus.Ad.Cfg.lg i h) := X.S.lg_mul i g hg h hh

theorem lg_inv' (i : X.I) (hg : g ∈ X.S.H) : _root_.Calculus.Ad.Cfg.lg i g⁻¹ = -_root_.Calculus.Ad.Cfg.lg i g := Sys.lg_inv (S := X.S) hg

theorem lg_one' (i : X.I) : _root_.Calculus.Ad.Cfg.lg i 1 = 0 := Sys.lg_one (S := X.S)

theorem cg_iff (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) : Cg i e g h ↔ At i e (h⁻¹ * g) := by
  rcases le_total e (dp X.na i) with he | he
  · exact ⟨fun _ => (at_base (mul_mem (inv_mem hh) hg) i).le he,
      fun _ => F_le (sub_mem (lg_mem' hg i) (lg_mem' hh i)) he⟩
  · exact (Sys.lg_inv_mul_mem_iff (S := X.S) (i := i) le_rfl he hh hg (lg_mem' hh i)
      (lg_mem' hg i)).symm

theorem Cg.symm (H : Cg i e g h) : Cg i e h g := F_symm H
theorem Cg.trans {g' : gen Ω} (h1 : Cg i e g h) (h2 : Cg i e h g') : Cg i e g g' := F_trans h1 h2
theorem Cg.le (H : Cg i e g h) (he : e' ≤ e) : Cg i e' g h := F_le H he
theorem Cg.at (H : Cg i e g h) (h2 : At i e h) : At i e g := F_of_sub H h2

theorem cg_of_dg {C : Finset X.I} (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) (hd : h⁻¹ * g ∈ dg C s)
    (hi : i ∈ C) : Cg i (s i) g h := (cg_iff hg hh).2 (dg_at hd hi)

theorem dg_of_cg (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) (hd : ∀ i ∈ C, Cg i (s i) g h) :
    h⁻¹ * g ∈ dg C s := mem_dg (mul_mem (inv_mem hh) hg) fun i hi => (cg_iff hg hh).1 (hd i hi)

theorem mod_le {k k' : ℕ} (h : k ≤ k') : M.ker (X.mod k') ≤ M.ker (X.mod k) :=
  Expansion.mker_anti M (X.mod_mem k') (Shared.ppow_dvd fun _ _ =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

theorem mod_le_dg {k : ℕ} (hk : X.na ≤ k) (C : Finset X.I) : M.ker (X.mod k) ≤ dg C (dp k) :=
  fun g hg => have hH : g ∈ X.S.H := mod_le hk hg
    mem_dg hH fun i _ => lg_mem_mod hH hg i

theorem fin_dg {s : X.I → ℤ} (hs : ∀ i, s i ≤ mf i) (C : Finset X.I) : (dg C s).FiniteIndex := by
  have := Expansion.mker_fin M (X.mod_mem (2 * X.T + X.na))
  exact Subgroup.finiteIndex_of_le ((mod_le_dg (X := X) (Nat.le_add_left _ _) C).trans
    (dg_le subset_rfl fun i _ => (hs i).trans (mf_le_dp (Nat.le_add_right _ _) i)))

theorem at_pow (hg : g ∈ X.S.H) {n : ℕ} (hn : _root_.Calculus.Ad.Cfg.pr i ^ mf i ∣ n) : At i (mf i) (g ^ n) := by
  obtain ⟨r, rfl⟩ := hn
  unfold At
  rw [_root_.Calculus.Ad.Cfg.lg_pow hg, dp_nsmul_cast, mul_comm, mul_smul]
  exact nsmul_mem (F_le (j := mf i) (pow_mem_F (κ := cp i) (mf i) (lg_mem' hg i))
    (by have := dp_nonneg X.na i; omega)) r


/-! ### The section -/

variable (X) in
/-- A section over `Q` from depth `ζ`. -/
abbrev GSec (Q : Finset X.I) (ζ : ℕ) (A : Set (gen Ω)) (B : ℕ) : Type 1 :=
  Sec (dg Q (dp ζ)) (dg Q X.S.m) (ball A B)

theorem nonempty_gsec {Q : Finset X.I} {ζ : ℕ} {A : Set (gen Ω)} {B : ℕ}
    (hF : Fl A B Q (dp ζ) X.S.m) : Nonempty (GSec X Q ζ A B) := by
  have := fin_dg (X := X) (s := X.S.m) (fun _ => le_rfl) Q
  refine nonempty_sec fun g hg => ?_
  obtain ⟨y, hy, hyH, hy'⟩ := hF (fun i => _root_.Calculus.Ad.Cfg.lg i g) fun i hi => dg_at hg hi
  exact ⟨y, hy.1, mem_dg hyH fun i hi => (hy' i hi).1,
    dg_of_cg (dg_H hg) hyH fun i hi => (hy' i hi).2⟩

/-- The components of `Q` over the prime `s`. -/
def loc (Q : Finset X.I) (s : X.l.primeFactors) : Finset (Comp s.1 M.𝔤) :=
  univ.filter fun κ => (⟨s, κ⟩ : X.I) ∈ Q

theorem mem_loc {Q : Finset X.I} {s : X.l.primeFactors} {κ : Comp s.1 M.𝔤} :
    κ ∈ loc Q s ↔ (⟨s, κ⟩ : X.I) ∈ Q := by simp [loc]

/-- The depth `k` units at the prime `s`. -/
def dps (k : ℕ) (s : X.l.primeFactors) : ℤ := (k * X.unit s.1 : ℕ)

theorem dps_eq (k : ℕ) (i : X.I) : dps k i.1 = dp k i := rfl

/-- The local part of `g` over `s`. -/
def rd (Q : Finset X.I) (s : X.l.primeFactors) (g : gen Ω) : LV s.1 M.𝔤 := fun κ =>
  if (⟨s, κ⟩ : X.I) ∈ Q then _root_.Calculus.Ad.Cfg.lg ⟨s, κ⟩ g else 0

/-- A global family supported over `s`. -/
def emb (s : X.l.primeFactors) (x : LV s.1 M.𝔤) : X.S.Vec := fun j =>
  (Pi.single (M := fun s : X.l.primeFactors => LV s.1 M.𝔤) s x) j.1 j.2

theorem emb_same (s : X.l.primeFactors) (x : LV s.1 M.𝔤) (κ : Comp s.1 M.𝔤) :
    emb s x ⟨s, κ⟩ = x κ := by simp [emb]

theorem emb_ne {s : X.l.primeFactors} (x : LV s.1 M.𝔤) {j : X.I} (h : j.1 ≠ s) :
    emb s x j = 0 := by simp [emb, h]

/-- `g` realizes the family `v` on `Q`. -/
def Rz (Q : Finset X.I) (v : X.S.Vec) (g : gen Ω) : Prop :=
  ∀ i ∈ Q, _root_.Calculus.Ad.Cfg.lg i g - v i ∈ (cp i).lat.F (mf i)

/-- `g` realizes the local family `x` over `s`. -/
def RzL (Q : Finset X.I) (s : X.l.primeFactors) (x : LV s.1 M.𝔤) (g : gen Ω) : Prop :=
  ∀ κ ∈ loc Q s, _root_.Calculus.Ad.Cfg.lg ⟨s, κ⟩ g - x κ ∈ κ.lat.F (X.l.factorization s.1)

/-- An element realizing `v`. -/
def rz {Q : Finset X.I} {ζ : ℕ} {A : Set (gen Ω)} {B : ℕ} (hF : Fl A B Q (dp ζ) X.S.m)
    (v : X.S.Vec) : gen Ω :=
  if h : ∀ i ∈ Q, v i ∈ (cp i).lat.F (dp ζ i) then (hF v h).choose else 1

theorem rz_spec {Q : Finset X.I} {ζ : ℕ} {A : Set (gen Ω)} {B : ℕ}
    (hF : Fl A B Q (dp ζ) X.S.m) {v : X.S.Vec} (h : ∀ i ∈ Q, v i ∈ (cp i).lat.F (dp ζ i)) :
    rz hF v ∈ dg Q (dp ζ) ∧ Rz Q v (rz hF v) := by
  rw [rz, dite_eq_left h]
  obtain ⟨-, hH, h'⟩ := (hF v h).choose_spec
  exact ⟨mem_dg hH fun i hi => (h' i hi).1, fun i hi => F_symm (h' i hi).2⟩

theorem emb_mem {Q : Finset X.I} {ζ : ℕ} {s : X.l.primeFactors} {x : LV s.1 M.𝔤}
    (hx : Lat (loc Q s) (dps ζ s) x) : ∀ i ∈ Q, emb s x i ∈ (cp i).lat.F (dp ζ i) := by
  rintro ⟨s', κ⟩ -
  by_cases h : s' = s
  · subst h; rw [emb_same]; exact (hx κ).1
  · rw [emb_ne x h]; exact zero_mem _

theorem Rz.loc {Q : Finset X.I} {s : X.l.primeFactors} {x : LV s.1 M.𝔤}
    (h : Rz Q (emb s x) g) : RzL Q s x g := fun κ hκ => by
  have := h ⟨s, κ⟩ (mem_loc.1 hκ)
  rwa [emb_same] at this

theorem rd_rzL (Q : Finset X.I) (s : X.l.primeFactors) (g : gen Ω) : RzL Q s (rd Q s g) g :=
  fun κ hκ => by rw [rd, ite_eq_left (mem_loc.1 hκ), sub_self]; exact zero_mem _

theorem rd_lat {Q : Finset X.I} {ζ : ℕ} (s : X.l.primeFactors) (hg : g ∈ dg Q (dp ζ)) :
    Lat (loc Q s) (dps ζ s) (rd Q s g) := fun κ => by
  by_cases h : (⟨s, κ⟩ : X.I) ∈ Q
  · rw [rd, ite_eq_left h]; exact ⟨dg_at (i := ⟨s, κ⟩) hg h, fun h' => absurd (mem_loc.2 h) h'⟩

  · rw [rd, ite_eq_right h]; exact ⟨zero_mem _, fun _ => rfl⟩

end

end StrongApprox.Gl
