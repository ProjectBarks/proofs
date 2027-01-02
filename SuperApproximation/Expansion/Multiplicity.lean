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

public import SuperApproximation.Expansion.Cheeger

/-!
# The Sarnak–Xue multiplicity argument

Let `V` be a space of functions on `G`, stable under `avg w` and under right translations.
If every nonzero subspace of `V` stable under right translations has dimension at least `m`,
and `m * ρ ^ (2 l) > |G| ‖w^{*l}‖²`, then `⟨avg w f, f⟩ ≤ ρ ‖f‖²` on `V` (`bound_of_mult`).

`gap_of_projections` combines such a bound on the "new" functions with bounds on the images
of a list of commuting projections, such as averaging over normal subgroups.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G] [Group G]

/-- Right translation. -/
def rtr (g : G) (f : G → ℝ) : G → ℝ := fun x => f (x * g)

theorem avg_rtr (w : G → ℝ) (g : G) (f : G → ℝ) : avg w (rtr g f) = rtr g (avg w f) := by
  funext x; simp [avg, rtr, mul_assoc]

theorem avg_add' (w f g : G → ℝ) : avg w (f + g) = avg w f + avg w g := avg_add w f g
theorem avg_sub' (w f g : G → ℝ) : avg w (f - g) = avg w f - avg w g := avg_sub w f g
theorem avg_smul' (w : G → ℝ) (c : ℝ) (f : G → ℝ) : avg w (c • f) = c • avg w f := avg_smul w c f
theorem avg_zero (w : G → ℝ) : avg w 0 = 0 := by funext x; simp [avg]

/-- `avg w` as a linear map. -/
def avgL (w : G → ℝ) : (G → ℝ) →ₗ[ℝ] G → ℝ where
  toFun := avg w
  map_add' := avg_add' w
  map_smul' := avg_smul' w

@[simp] theorem avgL_apply (w f : G → ℝ) : avgL w f = avg w f := rfl

/-- `⟨avg w f, f⟩ ≤ ρ ‖f‖²` for all `f ∈ V`. -/
def BoundOn (w : G → ℝ) (V : Submodule ℝ (G → ℝ)) (ρ : ℝ) : Prop :=
  ∀ f ∈ V, ip (avg w f) f ≤ ρ * nsq f

/-- `V` is stable under right translations. -/
def RInv (V : Submodule ℝ (G → ℝ)) : Prop := ∀ g, ∀ f ∈ V, rtr g f ∈ V

theorem eq_zero_of_nsq_le {f : G → ℝ} (h : nsq f ≤ 0) : f = 0 := by
  funext x
  have := (sq_le_nsq f x).trans h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

theorem nsq_pos {f : G → ℝ} (h : f ≠ 0) : 0 < nsq f :=
  lt_of_not_ge fun h' => h (eq_zero_of_nsq_le h')

theorem nsq_smul' (c : ℝ) (f : G → ℝ) : nsq (c • f) = c ^ 2 * nsq f := nsq_smul c f

theorem ip_smul_smul (c : ℝ) (f g : G → ℝ) : ip (c • f) (c • g) = c ^ 2 * ip f g := by
  change ip (fun x => c * f x) (fun x => c * g x) = _
  rw [ip_smul_left, ip_smul_right]; ring

/-- Normalize a nonzero vector. -/
theorem exists_normalize {f : G → ℝ} (hf : f ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ nsq (c • f) = 1 := by
  have h := nsq_pos hf
  refine ⟨(√(nsq f))⁻¹, by positivity, ?_⟩
  rw [nsq_smul', inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem boundOn_of_unit {w : G → ℝ} {V : Submodule ℝ (G → ℝ)} {ρ : ℝ}
    (h : ∀ f ∈ V, nsq f = 1 → ip (avg w f) f ≤ ρ) : BoundOn w V ρ := by
  intro f hf
  by_cases h0 : f = 0
  · subst h0; simp [avg_zero, ip, nsq]
  obtain ⟨c, hc, hc1⟩ := exists_normalize h0
  have := h _ (V.smul_mem c hf) hc1
  rw [avg_smul', ip_smul_smul] at this
  rw [nsq_smul'] at hc1
  refine le_of_mul_le_mul_left ?_ (pow_pos hc 2)
  calc _ ≤ ρ := this
    _ = _ := by rw [mul_left_comm, hc1, mul_one]

/-- An eigenvector of maximal eigenvalue for a symmetric averaging operator on an invariant
subspace. -/
theorem exists_max_eigen {w : G → ℝ} (hw : IsSymm w) {V : Submodule ℝ (G → ℝ)}
    (hV : ∀ f ∈ V, avg w f ∈ V) (hne : V ≠ ⊥) :
    ∃ f ∈ V, ∃ l : ℝ, nsq f = 1 ∧ avg w f = l • f ∧ BoundOn w V l := by
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, -, hc⟩ := exists_normalize h0
  set K : Set (G → ℝ) := {f | f ∈ V ∧ nsq f = 1} with hK
  have hcn : Continuous (nsq : (G → ℝ) → ℝ) := by unfold nsq; fun_prop
  have hcq : Continuous fun f : G → ℝ => ip (avg w f) f := by unfold ip avg; fun_prop
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := fun _ : G => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_ ?_
    · exact V.isClosed_of_finiteDimensional.inter (isClosed_eq hcn continuous_const)
    · rintro f ⟨-, hf⟩
      have : ∀ x, |f x| ≤ 1 := fun x =>
        abs_le_of_sq_le_sq' (by simpa [hf] using sq_le_nsq f x) zero_le_one |> abs_le.2
      exact ⟨fun x => (abs_le.1 (this x)).1, fun x => (abs_le.1 (this x)).2⟩
  obtain ⟨f, ⟨hfV, hf1⟩, hmax⟩ := hKc.exists_isMaxOn ⟨_, V.smul_mem c hf₀, hc⟩ hcq.continuousOn
  set l := ip (avg w f) f with hl
  have hb : BoundOn w V l := boundOn_of_unit fun g hg hg1 => hmax ⟨hg, hg1⟩
  refine ⟨f, hfV, l, hf1, ?_, hb⟩
  set r := avg w f - l • f with hr
  have hrV : r ∈ V := V.sub_mem (hV f hfV) (V.smul_mem l hfV)
  have hrf : ip r f = 0 := by
    change ip (fun x => avg w f x - l * f x) f = 0
    rw [ip_sub_left, ip_smul_left, ip_self, hf1, ← hl]; ring
  have hTr : ip (avg w f) r = nsq r := by
    have : avg w f = fun x => r x + l * f x := by funext x; simp [hr]
    rw [this, ip_add_left, ip_self, ip_smul_left, ip_comm f, hrf]; ring
  set D := l * nsq r - ip (avg w r) r with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (hb r hrV)
  have key : ∀ t : ℝ, 2 * t * nsq r ≤ t ^ 2 * D := fun t => by
    have := hb (fun x => f x + t * r x) (V.add_mem hfV (V.smul_mem t hrV))
    rw [avg_add, avg_smul, ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left,
      ip_smul_right, ip_smul_right, ip_avg_symm hw r f, ip_comm r, hTr, nsq_add, nsq_smul,
      ip_smul_right, ip_comm f r, hrf, hf1, ← hl] at this
    rw [hD]; linarith
  have : nsq r ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 := key (nsq r / (D + 1))
    have hD1 : 0 < D + 1 := by linarith
    set t := nsq r / (D + 1)
    have ht : t * (D + 1) = nsq r := div_mul_cancel₀ _ hD1.ne'
    have ht0 : 0 < t := by positivity
    rw [← ht] at h1
    nlinarith [mul_pos ht0 ht0, mul_nonneg (mul_pos ht0 ht0).le hD0]
  exact sub_eq_zero.1 (eq_zero_of_nsq_le this)

/-- An orthonormal basis of a space of functions. -/
theorem exists_orthonormal (E : Submodule ℝ (G → ℝ)) :
    ∃ e : Fin (finrank ℝ E) → G → ℝ, (∀ i, e i ∈ E) ∧
      ∀ i j, ip (e i) (e j) = if i = j then 1 else 0 := by
  let L : (G → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ G := (WithLp.linearEquiv 2 ℝ (G → ℝ)).symm
  let E' := E.map L.toLinearMap
  have hdim : finrank ℝ E' = finrank ℝ E := L.finrank_map_eq E
  let b := (stdOrthonormalBasis ℝ E').reindex (finCongr hdim)
  refine ⟨fun i => L.symm (b i), fun i => ?_, fun i j => ?_⟩
  · obtain ⟨f, hf, hfe⟩ := (b i).2
    simp only
    rw [← hfe]; simpa using hf
  · rw [← orthonormal_iff_ite.1 b.orthonormal i j]
    simp [ip, PiLp.inner_apply, L, mul_comm]

/-- Bessel's inequality. -/
theorem bessel {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → G → ℝ}
    (he : ∀ i j, ip (e i) (e j) = if i = j then 1 else 0) (a : G → ℝ) :
    ∑ i, ip a (e i) ^ 2 ≤ nsq a := by
  set c := fun i => ip a (e i)
  set b : G → ℝ := fun x => ∑ i, c i * e i x with hb
  have hib : ∀ g, ip g b = ∑ i, c i * ip g (e i) := fun g => by
    simp only [ip, hb, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  have h1 : ip a b = ∑ i, c i ^ 2 := by rw [hib]; simp [c, sq]
  have h2 : nsq b = ∑ i, c i ^ 2 := by
    rw [← ip_self, hib]
    refine sum_congr rfl fun i _ => ?_
    rw [ip_comm, hib]
    simp [he, sq]
  have := nsq_nonneg fun x => a x - b x
  rw [nsq_sub, h1, h2] at this
  linarith

theorem avg_eq_ip (a f : G → ℝ) (x : G) : avg a f x = ip (fun y => a (x * y⁻¹)) f := by
  unfold avg ip
  exact Fintype.sum_equiv ⟨fun s => s⁻¹ * x, fun y => x * y⁻¹, fun s => by simp,
    fun y => by simp⟩ _ _ fun s => by simp

theorem sum_nsq_avg_le {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → G → ℝ}
    (he : ∀ i j, ip (e i) (e j) = if i = j then 1 else 0) (a : G → ℝ) :
    ∑ i, nsq (avg a (e i)) ≤ Fintype.card G * nsq a := by
  unfold nsq
  rw [sum_comm]
  calc _ ≤ ∑ _x : G, nsq a := sum_le_sum fun x _ => by
        simp only [avg_eq_ip]
        refine (bessel he _).trans_eq ?_
        exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun _ => rfl
    _ = _ := by simp [nsq]

theorem avg_cpow_eigen [DecidableEq G] {w f : G → ℝ} {l : ℝ} (h : avg w f = l • f) (n : ℕ) :
    avg (cpow w n) f = l ^ n • f := by
  induction n with
  | zero => rw [cpow_zero, dirac_avg, pow_zero, one_smul]
  | succ n ih => rw [cpow_succ, avg_assoc, ih, avg_smul', h, smul_smul, pow_succ]

/-- The Sarnak–Xue bound. -/
theorem bound_of_mult [DecidableEq G] {w : G → ℝ} (hw : IsSymm w) {V : Submodule ℝ (G → ℝ)}
    (hV : ∀ f ∈ V, avg w f ∈ V) (hR : RInv V) {m ρ : ℝ} {n : ℕ} (hρ : 0 ≤ ρ) (hn : 0 < n)
    (hmult : ∀ E ≤ V, E ≠ ⊥ → RInv E → m ≤ finrank ℝ E)
    (hlt : Fintype.card G * nsq (cpow w n) ≤ m * ρ ^ (2 * n)) : BoundOn w V ρ := by
  by_cases hne : V = ⊥
  · subst hne; intro f hf; rw [(Submodule.mem_bot ℝ).1 hf]; simp [avg_zero, ip, nsq]
  obtain ⟨f, hfV, l, hf1, hfl, hb⟩ := exists_max_eigen hw hV hne
  intro g hg
  refine (hb g hg).trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg g))
  by_contra hlρ
  push Not at hlρ
  let E : Submodule ℝ (G → ℝ) := V ⊓ LinearMap.ker (avgL w - l • LinearMap.id)
  have hE : ∀ g, g ∈ E ↔ g ∈ V ∧ avg w g = l • g := fun g => by
    simp [E, sub_eq_zero]
  have hfE : f ∈ E := (hE f).2 ⟨hfV, hfl⟩
  have hEne : E ≠ ⊥ := fun h => by
    rw [h, Submodule.mem_bot] at hfE; subst hfE; simp [nsq] at hf1
  have hm := hmult E inf_le_left hEne fun s g hg => by
    rw [hE] at hg ⊢
    exact ⟨hR s g hg.1, by rw [avg_rtr, hg.2]; rfl⟩
  obtain ⟨e, heE, he⟩ := exists_orthonormal E
  have h1 := sum_nsq_avg_le he (cpow w n)
  have h2 : ∀ i, nsq (avg (cpow w n) (e i)) = l ^ (2 * n) := fun i => by
    rw [avg_cpow_eigen ((hE _).1 (heE i)).2, nsq_smul', ← ip_self, he]
    simp [← pow_mul, mul_comm]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (finrank_pos_iff_exists_ne_zero.2
    ⟨⟨f, hfE⟩, fun h => by
      have : f = 0 := congrArg Subtype.val h
      subst this; simp [nsq] at hf1⟩)
  have h3 : ρ ^ (2 * n) < l ^ (2 * n) := pow_lt_pow_left₀ hlρ hρ (by omega)
  have h4 : m * ρ ^ (2 * n) ≤ finrank ℝ E * ρ ^ (2 * n) :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  nlinarith [mul_lt_mul_of_pos_left h3 hd]

/-! ### Splitting off old functions -/

/-- A symmetric idempotent of the group algebra commuting with `w`, of total mass one. -/
structure IsProj (w π : G → ℝ) : Prop where
  symm : IsSymm π
  idem : avg π π = π
  comm : avg π w = avg w π
  sum_eq : ∑ s, π s = 1

/-- Functions killed by every projection in the list. -/
def newSpace : List (G → ℝ) → Submodule ℝ (G → ℝ)
  | [] => ⊤
  | π :: L => LinearMap.ker (avgL π) ⊓ newSpace L

theorem mem_newSpace {L : List (G → ℝ)} {f : G → ℝ} :
    f ∈ newSpace L ↔ ∀ π ∈ L, avg π f = 0 := by
  induction L with
  | nil => simp [newSpace]
  | cons π L ih => simp [newSpace, ih]

theorem rInv_newSpace (L : List (G → ℝ)) : RInv (newSpace L) := fun g f hf =>
  mem_newSpace.2 fun π hπ => by
    rw [avg_rtr, mem_newSpace.1 hf π hπ]; rfl

theorem avg_mem_newSpace {w : G → ℝ} {L : List (G → ℝ)} (hL : ∀ π ∈ L, IsProj w π)
    {f : G → ℝ} (hf : f ∈ newSpace L) : avg w f ∈ newSpace L :=
  mem_newSpace.2 fun π hπ => by
    rw [← avg_assoc, (hL π hπ).comm, avg_assoc, mem_newSpace.1 hf π hπ, avg_zero]

/-- If the bound `ρ` holds on mean zero functions in the image of each projection and on the
functions killed by all of them, then `avg w` has gap `1 - ρ`. -/
theorem gap_of_projections {w : G → ℝ} (hw : IsProb w) {ρ : ℝ} (L : List (G → ℝ))
    (hL : ∀ π ∈ L, IsProj w π) (hcomm : ∀ π ∈ L, ∀ σ ∈ L, avg π σ = avg σ π)
    (hold : ∀ π ∈ L, ∀ f : G → ℝ, avg π f = f → ∑ x, f x = 0 → ip (avg w f) f ≤ ρ * nsq f)
    (hnew : BoundOn w (newSpace L) ρ) : Gap w (1 - ρ) := by
  suffices H : ∀ L' : List (G → ℝ), (∀ π ∈ L', π ∈ L) → ∀ f : G → ℝ,
      (∀ π ∈ L, π ∉ L' → avg π f = 0) → ∑ x, f x = 0 → ip (avg w f) f ≤ ρ * nsq f by
    intro f hf
    rw [hw.sum_eq, sub_sub_cancel]
    exact H L (fun _ h => h) f (fun π h h' => absurd h h') hf
  intro L'
  induction L' with
  | nil => exact fun _ f hf _ => hnew f (mem_newSpace.2 fun π hπ => hf π hπ (by simp))
  | cons π L' ih =>
    intro hsub f hf hf0
    have hπL := hsub π (by simp)
    have hπ := hL π hπL
    set a := avg π f with ha
    set b := f - a with hb
    have haa : avg π a = a := by rw [ha, ← avg_assoc, hπ.idem]
    have ha0 : ∑ x, a x = 0 := by rw [ha, sum_avg, hf0, mul_zero]
    have hb0 : ∑ x, b x = 0 := by simp [hb, sum_sub_distrib, hf0, ha0]
    have hπb : avg π b = 0 := by rw [hb, avg_sub', haa, ← ha, sub_self]
    have h1 := hold π hπL a haa ha0
    have h2 := ih (fun σ h => hsub σ (by simp [h])) b (fun σ hσ hσ' => by
      by_cases e : σ = π
      · rw [e, hπb]
      · have := hf σ hσ (by simp [e, hσ'])
        rw [hb, avg_sub', this, ha, ← avg_assoc, hcomm σ hσ π hπL, avg_assoc, this, avg_zero,
          sub_self]) hb0
    have horth : ∀ g, avg π g = 0 → ∀ k, ip (avg π k) g = 0 := fun g hg k => by
      rw [ip_avg_symm hπ.symm, hg]; simp [ip]
    have hwa : avg w a = avg π (avg w f) := by rw [ha, ← avg_assoc, ← hπ.comm, avg_assoc]
    have hwb : avg π (avg w b) = 0 := by rw [← avg_assoc, hπ.comm, avg_assoc, hπb, avg_zero]
    have hfab : f = fun x => a x + b x := by funext x; simp [hb]
    rw [hfab, avg_add, ip_add_left, ip_add_right, ip_add_right, nsq_add, ha,
      horth b hπb, hwa, horth b hπb, ip_comm (avg w b), horth _ hwb, ← ha, ← hwa]
    linarith

end

end Expansion
