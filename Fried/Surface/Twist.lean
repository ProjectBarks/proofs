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

public import Fried.Surface.Pair

/-! Annuli, shears and Dehn twists of a realized gluing, and cell permutations. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Surface

open Set Filter Topology
open Fried.Anosov (Lane)

noncomputable section

variable {A B Q I : Type} {G : Fried.Gluing A B Q}

lemma isOpen_openStrip : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd

lemma sub_openSq : openSq ⊆ unitSq := fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

namespace Side
variable (D : Side G I)

/-! ### Annuli -/

/-- The parametrization of the annulus of lane `i`. -/
def par (i : I) (z : Plane) : Space G := D.dev i (D.L.n i * z.1) (D.acr z.2)

lemma par_add (i : I) (m : ℤ) (θ t : ℝ) : D.par i (θ + m, t) = D.par i (θ, t) := by
  simp only [par]
  rw [show (D.L.n i : ℝ) * (θ + m) = D.L.n i * θ + m * D.L.n i by ring, dev_add]

/-- The `m`-th lift of cell `q` in annulus coordinates. -/
def liftc (q : Q) (m : ℤ) (p : Plane) : Plane :=
  (((D.L.off q : ℕ) + (D.L.sw p).1 + m * D.L.n (D.L.lab q)) / D.L.n (D.L.lab q), D.acr (D.L.sw p).2)

lemma cont_liftc (q : Q) (m : ℤ) : Continuous (D.liftc q m) := by
  have := D.L.cont_sw; have := D.cont_acr; unfold liftc; fun_prop

lemma par_liftc (q : Q) (m : ℤ) {p : Plane} (hp : p ∈ unitSq) :
    D.par (D.L.lab q) (D.liftc q m p) = Space.pt G q p := by
  simp only [par, liftc]
  rw [mul_div_cancel₀ _ (D.n_pos _).ne', dev_add, D.acr_acr,
    dev_off _ _ (D.L.sw_mem' hp).1 (D.L.sw_mem' hp).2, D.L.sw_sw]

lemma exists_liftc {i : I} {z : Plane} (hz : z ∈ openStrip) {q : Q} {p : Plane} (hp : p ∈ unitSq)
    (h : D.par i z = Space.pt G q p) : D.L.lab q = i ∧ ∃ m, D.liftc q m p = z := by
  obtain ⟨e, j, hj, hs⟩ := D.dev_cases ((D.acr_inner _).2 hz) hp h
  subst hj
  refine ⟨D.L.lab_idx i j, ?_⟩
  have h0 := D.L.idx_off (D.L.idx i j)
  rw [D.L.lab_idx] at h0
  obtain ⟨m, hm⟩ := (D.L.idx_eq_iff i).1 h0
  refine ⟨m, Prod.ext ?_ (by simp only [liftc, e, D.acr_acr])⟩
  simp only [liftc, D.L.lab_idx]
  rw [div_eq_iff (D.n_pos _).ne', mul_comm z.1, hs]; nth_rw 2 [hm]; push_cast; ring

lemma isOpen_par_image (i : I) {U : Set Plane} (hU : U ⊆ openStrip) (ho : IsOpen U) :
    IsOpen (D.par i '' U) := by
  refine Space.isOpen_iff.2 fun q => ⟨⋃ m ∈ {_m : ℤ | D.L.lab q = i}, D.liftc q m ⁻¹' U,
    isOpen_biUnion fun m _ => ho.preimage (D.cont_liftc q m), fun p hp => ?_⟩
  simp only [mem_iUnion, mem_preimage, mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨h1, m, rfl⟩ := D.exists_liftc (hU hz) hp e
    exact ⟨m, h1, hz⟩
  · rintro ⟨m, rfl, h⟩
    exact ⟨_, h, D.par_liftc q m hp⟩

lemma sw_open (q : Q) {s t : ℝ} (hs : Space.Inner s) (ht : Space.Inner t) : D.L.sw (s, t) ∈ openSq := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hw := D.mem_sw hs' ⟨ht.1.le, ht.2.le⟩
  have key : ∀ r w, w ∈ unitSq → Space.pt G q (D.L.sw (s, t)) = Space.pt G r w → w = D.L.sw (s, t) := by
    intro r w hw' e
    obtain ⟨e1, ⟨-, e2⟩ | ⟨e2, -⟩ | ⟨e2, -⟩⟩ := D.cases hs' ht hw' e
    · rw [← D.L.sw_sw w]; exact congrArg _ (Prod.ext e2 e1)
    · exact absurd e2 hs.2.ne
    · exact absurd e2 hs.1.ne'
  generalize D.L.sw (s, t) = w at hw key
  obtain ⟨x, y⟩ := w
  rw [mem_unitSq] at hw
  simp only at hw
  refine ⟨⟨lt_of_le_of_ne hw.1.1 fun e => ?_, lt_of_le_of_ne hw.1.2 fun e => ?_⟩,
    ⟨lt_of_le_of_ne hw.2.1 fun e => ?_, lt_of_le_of_ne hw.2.2 fun e => ?_⟩⟩
  · subst e; have := Space.pt_right (G := G) (G.right.symm q) hw.2
    rw [Equiv.apply_symm_apply] at this
    simpa using key _ (_, _) ⟨one_mem01, hw.2⟩ this.symm
  · subst e; simpa using key _ (_, _) ⟨zero_mem01, hw.2⟩ (Space.pt_right q hw.2)
  · subst e; have := Space.pt_up (G := G) (G.up.symm q) hw.1
    rw [Equiv.apply_symm_apply] at this
    simpa using key _ (_, _) ⟨hw.1, one_mem01⟩ this.symm
  · subst e; simpa using key _ (_, _) ⟨hw.1, zero_mem01⟩ (Space.pt_up q hw.1)

lemma par_oriented (i : I) : ∃ z ∈ openStrip, (surface G).PositiveAt (D.par i) openStrip z := by
  have hn := D.n_pos i
  let z : Plane := (1 / 2 / D.L.n i, 1 / 2)
  have hz : (D.L.n i : ℝ) * z.1 = 1 / 2 := mul_div_cancel₀ _ hn.ne'
  refine ⟨z, half_inner, positiveAt_cell (D.L.idx i 0) D.c (D.M_det _ hn)
    (isOpen_openStrip.mem_nhds half_inner) ?_ ?_⟩
  · rw [D.M_act, hz, D.acr_half]; exact D.sw_open (D.L.idx i 0) half_inner half_inner
  · have h1 : ∀ᶠ w : Plane in 𝓝 z, (D.L.n i : ℝ) * w.1 ∈ Ioo (0 : ℝ) 1 :=
      (by fun_prop : Continuous fun w : Plane => (D.L.n i : ℝ) * w.1).continuousAt
        (isOpen_Ioo.mem_nhds (by rw [hz]; exact half_inner))
    filter_upwards [h1, isOpen_openStrip.mem_nhds (show z ∈ openStrip from half_inner)] with w hw hw'
    have := D.dev_eq i 0 (Ioo_subset_Icc_self hw) ((D.acr_mem _).2 (Ioo_subset_Icc_self hw'))
    rw [Int.cast_zero, zero_add] at this
    rw [D.M_act, par, this]

/-- The annulus of lane `i`. -/
def annulus (i : I) : Annulus (surface G) where
  param := D.par i
  periodic p _ := by have := D.par_add i 1 p.1 p.2; rwa [Int.cast_one] at this
  continuousOn := (D.L.cont_dev (realization G) i).comp
    (f := fun z : Plane => ((D.L.n i : ℝ) * z.1, D.acr z.2))
    ((continuous_const.mul continuous_fst).prodMk (D.cont_acr.comp continuous_snd)).continuousOn
    fun z hz => (D.acr_mem _).2 hz
  injOn p hp q hq h := by
    obtain ⟨e, m, hm⟩ := D.dev_inj ((D.acr_inner _).2 hp) ((D.acr_inner _).2 hq) h
    refine ⟨by rw [← D.acr_acr p.2, e, D.acr_acr], m, ?_⟩
    apply mul_left_cancel₀ (D.n_pos i).ne'
    linarith
  isOpen_image _ hU ho := D.isOpen_par_image i hU ho
  core := D.core i
  core_eq θ := by change D.core i θ = D.par i _; rw [core_apply, par, D.acr_half]
  oriented := D.par_oriented i

/-! ### Shears -/

open Classical in
/-- One turn in lane `i`. -/
def one (i : I) : I → ℕ := fun i' => if i' = i then 1 else 0

/-- The inverse shear. -/
def unshr (k : I → ℕ) (i : I) (z : Plane) : Plane := (z.1 - k i * D.L.n i * z.2, z.2)

lemma good_unshr (k : I → ℕ) : D.L.Good (D.unshr k) where
  cont i := by unfold unshr; fun_prop
  mem _ _ hz := hz
  per i m z _ := by simp only [unshr, Prod.mk.injEq, and_true]; ring
  bot i s := ⟨0, by simp [unshr]⟩
  top i s := ⟨-k i, by simp [unshr]; ring⟩

/-- The shear of lane `i`. -/
def twist (i : I) : Space G ≃ₜ Space G :=
  Lane.homeo (R := realization G) (Lane.good_shr (one i)) (D.good_unshr (one i))
    (fun _ _ _ => by simp [unshr, Lane.shr]) (fun _ _ _ => by simp [unshr, Lane.shr])

lemma shears_twist (i : I) : D.L.Shears (realization G) (one i) (D.twist i) :=
  fun j _ hz => (Lane.good_shr (Λ := D.L) (one i)).map_dev (R := realization G) j hz

lemma twist_dev (i : I) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.twist i (D.dev i s t) = D.dev i (s + D.L.n i * t) t := by
  have := D.shears_twist i i (s, t) ht
  simp only [Lane.shr, one, ite_true, Nat.cast_one, one_mul] at this
  exact this

lemma twist_dev_ne {i j : I} (h : j ≠ i) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.twist i (D.dev j s t) = D.dev j s t := by
  have := D.shears_twist i j (s, t) ht
  simp only [Lane.shr, one, h, ite_false, Nat.cast_zero, zero_mul, add_zero] at this
  exact this

lemma dev_from (q : Q) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    D.dev (D.L.lab q) ((D.L.off q : ℕ) + s) t =
      Space.pt G (D.L.next^[⌊s⌋₊] q) (D.L.sw (Int.fract s, t)) := by
  have := Lane.dev_nat (Λ := D.L) (R := realization G) (D.L.lab q) (D.L.off q) (t := t) hs
  rwa [D.L.idx_off] at this

lemma twist_from {i : I} {q : Q} (hq : D.L.lab q = i) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    D.twist i (Space.pt G (D.L.next^[⌊s⌋₊] q) (D.L.sw (Int.fract s, t))) =
      Space.pt G (D.L.next^[⌊s + G.len (D.L.vec i) * t⌋₊] q)
        (D.L.sw (Int.fract (s + G.len (D.L.vec i) * t), t)) := by
  subst hq
  rw [← D.dev_from q hs.1, twist_dev _ _ _ ht, D.L.len_eq, add_assoc,
    D.dev_from q (add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg _) ht.1))]

lemma twist_cell_ne {i : I} {q : Q} (hq : D.L.lab q ≠ i) {p : Plane} (hp : p ∈ unitSq) :
    D.twist i (Space.pt G q p) = Space.pt G q p := by
  have := D.mem_sw (D.L.sw_mem' hp).1 (D.L.sw_mem' hp).2
  rw [← D.L.sw_sw p, ← D.dev_off q (D.L.sw_mem' hp).1 (D.L.sw_mem' hp).2,
    D.twist_dev_ne hq _ (D.L.sw_mem' hp).2]

lemma twist_dev_fix (i j : I) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : j ≠ i ∨ ¬ Space.Inner t) : D.twist i (D.dev j s t) = D.dev j s t := by
  by_cases e : j = i
  · subst e
    have h := h.resolve_left (not_not.2 rfl)
    rw [twist_dev _ _ _ ht]
    rcases ht.1.eq_or_lt with rfl | h0
    · simp
    rcases ht.2.eq_or_lt with rfl | h1
    · simpa using D.dev_add j 1 s 1
    exact absurd ⟨h0, h1⟩ h
  · exact D.twist_dev_ne e s ht

lemma isDehnTwist (i : I) (pos : Bool) (hpos : D.τ 1 = if pos then 1 else -1) :
    IsDehnTwist (S := surface G) (D.core i) pos (D.twist i) := by
  refine ⟨D.annulus i, D.τ, SameClass.refl _, ?_, D.cont_τ.continuousOn, D.τ0, hpos, fun p hp => ?_,
    fun x hx => ?_⟩
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨(θ, 1 / 2), half_mem01, ((D.annulus i).core_eq θ).symm⟩
  · change D.twist i (D.par i p) = D.par i _
    have ht := (D.acr_mem _).2 hp
    obtain ⟨m, hm⟩ := D.τ_eq p.2
    rw [par, par, twist_dev _ _ _ ht, ← D.dev_add i m (_ * (p.1 + D.τ p.2)), hm]
    congr 1; ring
  · induction x using Space.ind with | h q p hp => ?_
    have hq := D.L.sw_mem' hp
    change D.twist i (Space.pt G q p) = Space.pt G q p
    rw [← D.L.sw_sw p, ← D.dev_off q hq.1 hq.2]
    refine D.twist_dev_fix i _ _ hq.2 ?_
    by_contra hc
    push Not at hc
    refine hx ⟨D.liftc q 0 p, (D.acr_inner _).2 hc.2, ?_⟩
    change D.par i _ = _
    rw [← hc.1, D.par_liftc q 0 hp]

/-! ### Equivariance -/

/-- The image of a point of cell `q` under the shear of lane `i`. -/
lemma twist_cell (i : I) (q : Q) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.L.lab q = i → D.twist i (Space.pt G q (D.L.sw (s, t))) =
      Space.pt G (D.L.next^[⌊s + D.L.n i * t⌋₊] q) (D.L.sw (Int.fract (s + D.L.n i * t), t))) ∧
    (D.L.lab q ≠ i → D.twist i (Space.pt G q (D.L.sw (s, t))) = Space.pt G q (D.L.sw (s, t))) := by
  refine ⟨fun e => ?_, fun e => D.twist_cell_ne e (D.mem_sw hs ht)⟩
  subst e
  rw [← D.dev_off q hs ht, twist_dev _ _ _ ht, add_assoc,
    D.dev_from q (add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg _) ht.1))]

variable {π : Equiv.Perm Q} {ρ : I → I} {f : Space G ≃ₜ Space G}

lemma n_map (hπ : ∀ q, D.L.next (π q) = π (D.L.next q)) (hρ : ∀ q, D.L.lab (π q) = ρ (D.L.lab q))
    (q : Q) : D.L.n (ρ (D.L.lab q)) = D.L.n (D.L.lab q) := by
  rw [← D.L.len_eq, ← D.L.len_eq, ← hρ]
  refine (Nat.card_congr (π.subtypeEquiv fun r => ?_)).symm
  rw [D.L.label, D.L.label, ← D.L.cyc, ← D.L.cyc]
  have := G.finite
  refine ⟨Gluing.sameCycle_map hπ, fun h => ?_⟩
  have hπ' : ∀ q, D.L.next (π.symm q) = π.symm (D.L.next q) := fun q => by
    rw [Equiv.eq_symm_apply, ← hπ, Equiv.apply_symm_apply]
  simpa using Gluing.sameCycle_map hπ' h

lemma twist_equiv (hπ : ∀ q, D.L.next (π q) = π (D.L.next q)) (hρ : ∀ q, D.L.lab (π q) = ρ (D.L.lab q))
    (hinj : Function.Injective ρ) (hf : ∀ q, ∀ p ∈ unitSq, f (Space.pt G q p) = Space.pt G (π q) p)
    (i : I) (x : Space G) : D.twist (ρ i) (f x) = f (D.twist i x) := by
  induction x using Space.ind with | h q p hp => ?_
  obtain ⟨hs, ht⟩ := D.L.sw_mem' hp
  rw [← D.L.sw_sw p]
  rw [hf _ _ (D.mem_sw hs ht)]
  by_cases e : D.L.lab q = i
  · subst e
    rw [(D.twist_cell _ _ hs ht).1 rfl, (D.twist_cell _ _ hs ht).1 (hρ q), D.n_map hπ hρ,
      hf _ _ (D.mem_sw (Lane.fract_mem _) ht)]
    congr 1
    exact (Function.Semiconj.iterate_right (f := π) (fun q => (hπ q).symm) _ q).symm
  · rw [(D.twist_cell _ _ hs ht).2 e, (D.twist_cell _ _ hs ht).2 (by rw [hρ]; exact hinj.ne e),
      hf _ _ (D.mem_sw hs ht)]

lemma image_core (hρ : ∀ q, D.L.lab (π q) = ρ (D.L.lab q))
    (hinj : Function.Injective ρ) (hf : ∀ q, ∀ p ∈ unitSq, f (Space.pt G q p) = Space.pt G (π q) p)
    (i : I) : f '' range (D.core i) = range (D.core (ρ i)) := by
  ext x
  rw [mem_range_core]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨q, rfl, s, hs, rfl⟩ := (D.mem_range_core i y).1 hy
    exact ⟨π q, hρ q, s, hs, (hf _ _ (D.mem_sw hs half_mem01)).symm⟩
  · rintro ⟨q, hq, s, hs, rfl⟩
    obtain ⟨q, rfl⟩ := π.surjective q
    rw [hρ] at hq
    exact ⟨_, (D.mem_range_core i _).2 ⟨q, hinj hq, s, hs, rfl⟩, hf _ _ (D.mem_sw hs half_mem01)⟩


end Side
/-- The twist about curve `v`. -/
def twist (G : Fried.Gluing A B Q) : A ⊕ B → Space G ≃ₜ Space G
  | .inl a => (hside G).twist a
  | .inr b => (vside G).twist b

lemma isShear_twist (v : A ⊕ B) : (realization G).IsShear v (twist G v) := by
  rcases v with a | b
  · exact ⟨fun q hq s hs t ht => (hside G).twist_from hq hs ht, fun q hq p hp => (hside G).twist_cell_ne hq hp⟩
  · exact ⟨fun q hq s hs t ht => (vside G).twist_from hq hs ht, fun q hq p hp => (vside G).twist_cell_ne hq hp⟩

lemma isDehnTwist_twist (v : A ⊕ B) : IsDehnTwist (S := surface G) (curve G v) v.isLeft (twist G v) := by
  rcases v with a | b
  · exact (hside G).isDehnTwist a true rfl
  · exact (vside G).isDehnTwist b false rfl

/-! ### Cell permutations -/

section perm
variable {π : Equiv.Perm Q}

lemma compat_perm (h : (comb G).Aut π) : Space.Compat G fun q => Space.pt G (π q) :=
  ⟨fun q y hy => by rw [Space.pt_right _ hy, ← comb_right, h.right],
   fun q x hx => by rw [Space.pt_up _ hx, ← comb_up, h.up]⟩

lemma aut_symm (h : (comb G).Aut π) : (comb G).Aut π.symm :=
  ⟨fun q => by rw [Equiv.eq_symm_apply, ← h.right, Equiv.apply_symm_apply],
   fun q => by rw [Equiv.eq_symm_apply, ← h.up, Equiv.apply_symm_apply]⟩

/-- The homeomorphism induced by an automorphism of the gluing. -/
def permHomeo (h : (comb G).Aut π) : Space G ≃ₜ Space G where
  toFun := Space.lift _ (compat_perm h)
  invFun := Space.lift _ (compat_perm (aut_symm h))
  left_inv x := by
    induction x using Space.ind with | h q p hp => ?_
    rw [Space.lift_pt _ _ hp, Space.lift_pt _ _ hp, Equiv.symm_apply_apply]
  right_inv x := by
    induction x using Space.ind with | h q p hp => ?_
    rw [Space.lift_pt _ _ hp, Space.lift_pt _ _ hp, Equiv.apply_symm_apply]
  continuous_toFun := Space.continuous_lift _ fun q => (Space.continuous_pt _).continuousOn
  continuous_invFun := Space.continuous_lift _ fun q => (Space.continuous_pt _).continuousOn

lemma permHomeo_pt (h : (comb G).Aut π) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    permHomeo h (Space.pt G q p) = Space.pt G (π q) p := Space.lift_pt (compat_perm h) q hp

lemma hpow_permHomeo (h : (comb G).Aut π) (k : ℕ) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    hpow (permHomeo h) k (Space.pt G q p) = Space.pt G ((π : Q → Q)^[k] q) p := by
  rw [hpow_apply]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, permHomeo_pt h _ hp]

lemma permHomeo_oriented (h : (comb G).Aut π) :
    PreservesOrientation (S := surface G) (permHomeo h) := by
  obtain ⟨q⟩ := G.nonempty
  have ht : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ (Space.chart G q 0).target := by
    rw [Space.chart_target, Space.winU_zero]; exact half_mem_open
  refine ⟨Space.chart G q 0, ⟨q, 0, rfl⟩, _, ht, positiveAt_cell (M := 1) (π q) 0 (by simp)
    ((Space.chart G q 0).open_target.mem_nhds ht) (by simpa using half_mem_open) ?_⟩
  filter_upwards [Space.isOpen_openSq.mem_nhds half_mem_open] with z hz
  change permHomeo h (Space.dev G q z) = _
  rw [Space.dev_self q (sub_openSq hz)]
  simp only [act_one, add_zero]
  exact permHomeo_pt h q (sub_openSq hz)

end perm


end
end Fried.Surface
