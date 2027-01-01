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

public import FunctionFieldKernel.Approx.Reduce

/-!
# Strong approximation from noncentral elements of the factors of the closure

`N X v` is the group of elements of `G v` that can be approximated by global elements which
are arbitrarily close to `1` on any finite set of other places and integral elsewhere. It is
normal by weak approximation.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace StrongApproximation

open KernelCore.Approx Classical

namespace Sys

variable {ι Γ : Type} [Group Γ] {G : ι → Type} [∀ v, Group (G v)] (X : Sys ι Γ G)

/-- Global elements deep on `W` and integral at every other place but `v`. -/
def R (v : ι) (W : Finset ι) (n : ℕ) : Subgroup Γ where
  carrier := {r | ∀ w, w ≠ v → X.f w r ∈ X.K w 0 ∧ (w ∈ W → X.f w r ∈ X.K w n)}
  mul_mem' ha hb w hw := by
    rw [map_mul]; exact ⟨mul_mem (ha w hw).1 (hb w hw).1, fun h =>
      mul_mem ((ha w hw).2 h) ((hb w hw).2 h)⟩
  one_mem' w _ := by rw [map_one]; exact ⟨one_mem _, fun _ => one_mem _⟩
  inv_mem' ha w hw := by
    rw [map_inv]; exact ⟨inv_mem (ha w hw).1, fun h => inv_mem ((ha w hw).2 h)⟩

/-- Some element of `R v W n` lies in the coset `g K_v(m)`. -/
def Hit (v : ι) (W : Finset ι) (n : ℕ) (g : G v) (m : ℕ) : Prop :=
  ∃ r ∈ R X v W n, g⁻¹ * X.f v r ∈ X.K v m

/-- The coset `g K_v(m)` is hit for every requirement away from `v`. -/
def Good (v : ι) (g : G v) (m : ℕ) : Prop := ∀ W n, Hit X v W n g m

/-- Nested cosets inside `K v 0` have a common point. -/
def Lim (v : ι) : Prop := ∀ c : ℕ → G v, (∀ m, c m ∈ X.K v 0) →
  (∀ m, (c m)⁻¹ * c (m + 1) ∈ X.K v m) → ∃ g, ∀ m, (c m)⁻¹ * g ∈ X.K v m

variable {X}

theorem R_mono {v : ι} {W W' : Finset ι} {n n' : ℕ} (hW : W ⊆ W') (hn : n ≤ n') :
    R X v W' n' ≤ R X v W n := fun _ hr w hw =>
  ⟨(hr w hw).1, fun h => X.anti w hn ((hr w hw).2 (hW h))⟩

theorem exists_conj' (v : ι) (g : G v) (n : ℕ) :
    ∃ n', ∀ u ∈ X.K v n', g * u * g⁻¹ ∈ X.K v n := by
  simpa using X.conj v g⁻¹ n

variable (X) in
/-- The factor at `v` of the closure of `Γ`. -/
def N (v : ι) : Subgroup (G v) where
  carrier := {g | ∀ m, Good X v g m}
  one_mem' _ _ _ := ⟨1, one_mem _, by simp⟩
  mul_mem' {x y} hx hy m W n := by
    obtain ⟨n', hn'⟩ := X.conj v y m
    obtain ⟨r, hr, hrx⟩ := hx n' W n
    obtain ⟨s, hs, hsy⟩ := hy m W n
    refine ⟨r * s, mul_mem hr hs, ?_⟩
    convert mul_mem (hn' _ hrx) hsy using 1
    simp [mul_assoc]
  inv_mem' {x} hx m W n := by
    obtain ⟨n', hn'⟩ := exists_conj' (X := X) v x m
    obtain ⟨r, hr, hrx⟩ := hx n' W n
    refine ⟨r⁻¹, inv_mem hr, ?_⟩
    convert hn' _ (inv_mem hrx) using 1
    simp [mul_assoc]

theorem mem_N {v : ι} {g : G v} : g ∈ N X v ↔ ∀ m, Good X v g m := Iff.rfl

theorem normal_N [DecidableEq ι] (hW : X.Weak) (v : ι) : (N X v).Normal := by
  refine ⟨fun g hg h m W n => ?_⟩
  obtain ⟨m', hm'⟩ := exists_conj' (X := X) v h m
  obtain ⟨m'', hm''⟩ := X.conj v g m'
  obtain ⟨c, hc⟩ := hW {v} (Pi.mulSingle v h) (max m'' m')
  have hc : h⁻¹ * X.f v c ∈ X.K v (max m'' m') := by
    simpa using hc v (Finset.mem_singleton_self v)
  set W' := W ∪ (X.ae c).toFinset
  obtain ⟨n', hn'⟩ := KernelCore.Approx.Sys.exists_conj (X := X) W' (fun w => (X.f w c)⁻¹) n
  obtain ⟨r, hr, hrg⟩ := hg m' W' n'
  refine ⟨c * r * c⁻¹, fun w hw => ?_, ?_⟩
  · simp only [map_mul, map_inv]
    by_cases hw' : w ∈ W'
    · have := hn' w hw' _ ((hr w hw).2 hw')
      rw [inv_inv] at this
      exact ⟨X.anti w (Nat.zero_le n) this, fun _ => this⟩
    · have hcw : X.f w c ∈ X.K w 0 := by
        by_contra hb
        exact hw' (Finset.mem_union_right _ ((X.ae c).mem_toFinset.2 hb))
      exact ⟨mul_mem (mul_mem hcw (hr w hw).1) (inv_mem hcw),
        fun h => absurd (Finset.mem_union_left _ h) hw'⟩
  · have hc' := X.anti v (le_max_right m'' m') hc
    have := hm' _ (mul_mem (mul_mem (hm'' _ (X.anti v (le_max_left m'' m') hc)) hrg)
      (inv_mem hc'))
    convert this using 1
    simp only [map_mul, map_inv]; group

/-- One of finitely many cosets is good if each requirement is met in one of them. -/
theorem exists_good_of [DecidableEq ι] {v : ι} {m : ℕ} (C : Finset (G v))
    (h : ∀ W n, ∃ c ∈ C, Hit X v W n c m) : ∃ c ∈ C, Good X v c m := by
  induction C using Finset.induction_on with
  | empty => obtain ⟨c, hc, -⟩ := h ∅ 0; simp at hc
  | insert c C _ ih =>
    by_cases hc : Good X v c m
    · exact ⟨c, Finset.mem_insert_self _ _, hc⟩
    simp only [Good, not_forall] at hc
    obtain ⟨W₀, n₀, h₀⟩ := hc
    obtain ⟨d, hd, hdg⟩ := ih fun W n => by
      obtain ⟨d, hd, r, hr, hrd⟩ := h (W ∪ W₀) (max n n₀)
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd ⟨r, R_mono Finset.subset_union_right (le_max_right _ _) hr, hrd⟩ h₀
      · exact ⟨d, hd, r, R_mono Finset.subset_union_left (le_max_left _ _) hr, hrd⟩
    exact ⟨d, Finset.mem_insert_of_mem hd, hdg⟩

/-- A good coset inside `K v 0` contains a point of `N v`. -/
theorem exists_mem_N [DecidableEq ι] (hK : X.CompactK) {v : ι} (hL : Lim X v) {c : G v}
    (hc0 : c ∈ X.K v 0) {m₀ : ℕ} (hc : Good X v c m₀) :
    ∃ g ∈ N X v, c⁻¹ * g ∈ X.K v m₀ := by
  -- a good subcoset of level `m₀ + m + 1`
  have step : ∀ (m : ℕ) (d : G v), d ∈ X.K v 0 → Good X v d (m₀ + m) →
      ∃ e, e ∈ X.K v 0 ∧ d⁻¹ * e ∈ X.K v (m₀ + m) ∧ Good X v e (m₀ + (m + 1)) := by
    intro m d hd0 hd
    obtain ⟨C, hC⟩ := hK v (m₀ + (m + 1))
    obtain ⟨e, he, heg⟩ := exists_good_of (X := X) (v := v) (m := m₀ + (m + 1))
      ((C.image fun e => d * e).filter fun e => d⁻¹ * e ∈ X.K v (m₀ + m)) fun W n => by
        obtain ⟨r, hr, hrd⟩ := hd W n
        obtain ⟨e, he, her⟩ := hC _ (X.anti v (Nat.zero_le _) hrd)
        refine ⟨d * e, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ he, ?_⟩, r, hr,
          by simpa [mul_assoc] using her⟩
        have := mul_mem hrd (inv_mem (X.anti v (Nat.le_succ _) her))
        simpa [mul_assoc] using this
    have hde := (Finset.mem_filter.1 he).2
    exact ⟨e, by simpa using mul_mem hd0 (X.anti v (Nat.zero_le _) hde), hde, heg⟩
  let T : ℕ → Type := fun m => {d : G v // d ∈ X.K v 0 ∧ Good X v d (m₀ + m)}
  let nx : ∀ m, T m → T (m + 1) := fun m d =>
    ⟨(step m d.1 d.2.1 d.2.2).choose, (step m d.1 d.2.1 d.2.2).choose_spec.1,
      (step m d.1 d.2.1 d.2.2).choose_spec.2.2⟩
  let seq : ∀ m, T m := fun m => Nat.rec (motive := T) ⟨c, hc0, hc⟩ nx m
  have hseq : ∀ m, ((seq m).1)⁻¹ * (seq (m + 1)).1 ∈ X.K v (m₀ + m) := fun m =>
    (step m (seq m).1 (seq m).2.1 (seq m).2.2).choose_spec.2.1
  obtain ⟨s, hs⟩ : ∃ s : ℕ → G v, ∀ m, s m = (seq m).1 := ⟨_, fun _ => rfl⟩
  simp only [← hs] at hseq
  obtain ⟨g, hg⟩ := hL s (fun m => hs m ▸ (seq m).2.1)
    fun m => X.anti v (Nat.le_add_left _ _) (hseq m)
  have hg' : ∀ m, (s m)⁻¹ * g ∈ X.K v (m₀ + m) := fun m => by
    have key : ∀ j, (s m)⁻¹ * s (m + j) ∈ X.K v (m₀ + m) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have := mul_mem ih (X.anti v (by omega) (hseq (m + j)))
        rw [← add_assoc]; simpa [mul_assoc] using this
    have := mul_mem (key m₀) (X.anti v (by omega) (hg (m + m₀)))
    simpa [mul_assoc] using this
  refine ⟨g, fun m W n => ?_, ?_⟩
  rotate_left
  · have := hg' 0; rwa [hs] at this
  obtain ⟨r, hr, hrd⟩ := (seq m).2.2 W n
  rw [← hs] at hrd
  refine ⟨r, hr, X.anti v (Nat.le_add_left m m₀) ?_⟩
  simpa [mul_assoc] using mul_mem (inv_mem (hg' m)) hrd

/-- If every requirement is met by an element of `K v a` outside `K v b`, then `N v` has an
element of `K v a` outside `K v b`. -/
theorem exists_mem_N_annulus [DecidableEq ι] (hK : X.CompactK) {v : ι} (hL : Lim X v)
    {a b : ℕ} (hab : a ≤ b)
    (h : ∀ W n, ∃ r ∈ R X v W n, X.f v r ∈ X.K v a ∧ X.f v r ∉ X.K v b) :
    ∃ g ∈ N X v, g ∈ X.K v a ∧ g ∉ X.K v b := by
  obtain ⟨C, hC⟩ := hK v b
  obtain ⟨c, hc, hcg⟩ := exists_good_of (X := X) (v := v) (m := b)
    (C.filter fun c => c ∈ X.K v a ∧ c ∉ X.K v b) fun W n => by
      obtain ⟨r, hr, hra, hrb⟩ := h W n
      obtain ⟨c, hc, hcr⟩ := hC _ (X.anti v (Nat.zero_le _) hra)
      refine ⟨c, Finset.mem_filter.2 ⟨hc, ?_, fun hcb => hrb ?_⟩, r, hr, hcr⟩
      · simpa using mul_mem hra (inv_mem (X.anti v hab hcr))
      · simpa using mul_mem hcb hcr
  obtain ⟨-, hca, hcb⟩ := Finset.mem_filter.1 hc
  obtain ⟨g, hg, hcg⟩ := exists_mem_N hK hL (X.anti v (Nat.zero_le _) hca) hcg
  exact ⟨g, hg, by simpa using mul_mem hca (X.anti v hab hcg),
    fun hgb => hcb (by simpa using mul_mem hgb (inv_mem hcg))⟩

theorem single_mem_Z [DecidableEq ι] {v : ι} {g : G v} (hg : g ∈ N X v) {V : Finset ι}
    (hv : v ∈ V) : Pi.mulSingle v g ∈ X.Z V := fun n => by
  obtain ⟨r, hr, hrg⟩ := hg n V n
  refine ⟨r, fun w hw => (hr w fun e => hw (e ▸ hv)).1, fun w hw => ?_⟩
  · by_cases hwv : w = v
    · subst hwv; simpa using hrg
    · simpa [hwv] using (hr w hwv).2 hw

theorem mem_Z_of_N [DecidableEq ι] (V B : Finset ι) (hB : ∀ v ∉ B, N X v = ⊤)
    (x : ∀ v, G v) (hx : ∀ v ∈ B, x v = 1) : x ∈ X.Z V := by
  have key : ∀ W ⊆ V, (fun v => if v ∈ W then x v else 1) ∈ X.Z V := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => one_mem (X.Z V)
    | insert v W hvW ih =>
      intro hWV
      have ih := ih ((Finset.subset_insert _ _).trans hWV)
      have hv : Pi.mulSingle v (x v) ∈ X.Z V := by
        by_cases hvB : v ∈ B
        · rw [hx v hvB, Pi.mulSingle_one]; exact one_mem _
        · exact single_mem_Z (hB v hvB ▸ Subgroup.mem_top _) (hWV (Finset.mem_insert_self _ _))
      convert mul_mem hv ih using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  intro n
  obtain ⟨r, hr, h⟩ := key V subset_rfl n
  exact ⟨r, hr, fun v hv => by simpa [hv] using h v hv⟩

/-- **Strong approximation** from weak approximation, when `N v = G v` outside `B`. -/
theorem strong_of_N (hW : X.Weak) (B : Finset ι) (hB : ∀ v ∉ B, N X v = ⊤) : X.Strong := by
  classical
  intro T g n
  let y : ∀ v, G v := fun v => if v ∈ T then g v else 1
  obtain ⟨a, ha⟩ := hW B y n
  set V := T ∪ B ∪ (X.ae a).toFinset
  have haV : a ∈ X.ΓV V := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ ((X.ae a).mem_toFinset.2 h))
  let z : ∀ v, G v := fun v => if v ∈ B then 1 else (X.f v a)⁻¹ * y v
  have hz : z ∈ X.Z V := mem_Z_of_N V B hB z fun v hv => ite_eq_left hv
  obtain ⟨b, hb, hbz⟩ := hz n
  have hall : ∀ v ∈ V, (y v)⁻¹ * X.f v (a * b) ∈ X.K v n := fun v hv => by
    have h := hbz v hv
    rw [map_mul]
    by_cases hvB : v ∈ B
    · simp only [z, hvB, ite_true, inv_one, one_mul] at h
      simpa [mul_assoc] using mul_mem (ha v hvB) h
    · simpa [z, hvB, mul_assoc] using h
  refine ⟨a * b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [y, hv] using hall v (by simp [V, hv])
  · by_cases hvV : v ∈ V
    · simpa [y, hv] using X.anti v (Nat.zero_le n) (hall v hvV)
    · exact (mul_mem haV hb) v hvV

end Sys

end StrongApproximation
