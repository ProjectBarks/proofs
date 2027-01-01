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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Defs
public import DegreeSixKernel.CountCover.Mt.Cv.Cov
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The central quotient of prime order

A proper central layer `N` of the kernel yields a continuous character `χ : C → 𝔽_q`, and
hence a central extension `Ĝ / ker χ → G(𝔸_f)` by `𝔽_q`, split over `G(ℚ)` and over `K(lev)`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open DegreeSixKernel KernelCore
open scoped Topology

/-- A nontrivial finite abelian group has a nontrivial character to some `𝔽_l`. -/
theorem exists_char_of_finite {Q : Type*} [CommGroup Q] [Finite Q] {q : Q} (hq : q ≠ 1) :
    ∃ l : ℕ, l.Prime ∧ ∃ f : Q →* Multiplicative (ZMod l), ∃ x, f x ≠ 1 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  obtain ⟨i, -⟩ : ∃ i, e q i ≠ 1 := by
    by_contra h
    push Not at h
    exact hq ((MulEquiv.map_eq_one_iff e).mp (funext h))
  have hl : (n i).minFac.Prime := Nat.minFac_prime (hn i).ne'
  have := Fact.mk hl
  let f : Q →* Multiplicative (ZMod (n i).minFac) :=
    (AddMonoidHom.toMultiplicative
      (ZMod.castHom (Nat.minFac_dvd (n i)) (ZMod (n i).minFac)).toAddMonoidHom).comp
      ((Pi.evalMonoidHom (fun i => Multiplicative (ZMod (n i))) i).comp e.toMonoidHom)
  classical
  refine ⟨_, hl, f, e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)), ?_⟩
  intro h
  have h' : ZMod.castHom (Nat.minFac_dvd (n i)) (ZMod (n i).minFac)
      (Multiplicative.toAdd (e (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) i)) = 0 := h
  rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_same, toAdd_ofAdd, map_one] at h'
  exact one_ne_zero h'

variable {Z : Setup}

/-- A continuous nontrivial character `C → 𝔽_q`, invariant under conjugation. Values
outside `C` carry no meaning. -/
structure PQ (X : Completion Z) (q : ℕ) where
  prime : q.Prime
  χ : X.E → ZMod q
  mul : ∀ c ∈ X.C, ∀ d ∈ X.C, χ (c * d) = χ c + χ d
  conj : ∀ (e : X.E), ∀ c ∈ X.C, χ (e * c * e⁻¹) = χ c
  near : ∃ H : Subgroup X.E, IsOpen (H : Set X.E) ∧ ∀ c ∈ X.C, c ∈ H → χ c = 0
  ne : ∃ c ∈ X.C, χ c ≠ 0

theorem cj_eq_of_central {X : Completion Z} {N : Subgroup X.E} (hc : X.Central N) {c : X.E}
    (h : c ∈ X.C) (e : X.E) : e * c * e⁻¹ * c⁻¹ ∈ N := hc c h e

/-- A proper central layer yields a character to some `𝔽_q`. -/
theorem exists_pq {X : Completion Z} (hA : X.Api) {N : Subgroup X.E} (hN : X.IsLayer N)
    (hc : X.Central N) (hne : N ≠ X.C) : ∃ q, ∃ P : PQ X q, ∀ c ∈ N, P.χ c = 0 := by
  classical
  obtain ⟨hle, hnorm, hcl⟩ := hN
  obtain ⟨c₀, hc₀, hc₀N⟩ : ∃ c ∈ X.C, c ∉ N := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle h)
  obtain ⟨H, hH, hHU⟩ := X.basisE ((fun x => c₀ * x) ⁻¹' (N : Set X.E)ᶜ)
    ((hcl.isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa using hc₀N))
  -- `M = (N ⊔ H) ⊓ C`, inside `C`
  let M : Subgroup X.C := (N ⊔ H).subgroupOf X.C
  have hNM : ∀ d : X.C, (d : X.E) ∈ N → d ∈ M := fun d hd => Subgroup.mem_sup_left hd
  have hcomm : ∀ (d : X.C) (e : X.E), e * d * e⁻¹ * (d : X.E)⁻¹ ∈ N := fun d e => hc d d.2 e
  have : M.Normal := ⟨fun d hd e => by
    have h1 : X.cj e d * d⁻¹ ∈ M := hNM _ (hcomm d e)
    have h2 := mul_mem h1 hd
    rw [inv_mul_cancel_right] at h2
    exact h2⟩
  have : CompactSpace X.C := isCompact_iff_compactSpace.1 hA.compact_C
  have hMO : IsOpen (M : Set X.C) :=
    (Subgroup.isOpen_mono (le_sup_right : H ≤ N ⊔ H) hH).preimage continuous_subtype_val
  have : Finite (X.C ⧸ M) := Subgroup.quotient_finite_of_isOpen _ hMO
  let _ : CommGroup (X.C ⧸ M) :=
    { (inferInstance : Group (X.C ⧸ M)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        refine hNM _ ?_
        have := hcomm a⁻¹ b⁻¹
        simp only [inv_inv] at this
        simpa [mul_assoc] using this }
  let pr : X.C →* X.C ⧸ M := QuotientGroup.mk' M
  have hpr : pr ⟨c₀, hc₀⟩ ≠ 1 := fun h => by
    have h1 : c₀ ∈ N ⊔ H := (QuotientGroup.eq_one_iff (N := M) ⟨c₀, hc₀⟩).1 h
    obtain ⟨n, hn, e, he, hne'⟩ := Subgroup.mem_sup_of_normal_left.1 h1
    have : c₀ * e⁻¹ ∈ (N : Set X.E)ᶜ := hHU (inv_mem he)
    exact this (by rw [← hne', mul_inv_cancel_right]; exact hn)
  obtain ⟨q, hq, f, x, hx⟩ := exists_char_of_finite hpr
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective M x
  let y : X.C → ZMod q := fun c => Multiplicative.toAdd (f (pr c))
  refine ⟨q, ⟨hq, fun e => if h : e ∈ X.C then y ⟨e, h⟩ else 0, ?_, ?_, ?_, ?_⟩, fun c hcN => ?_⟩
  · intro c hc d hd
    rw [dite_eq_left (mul_mem hc hd), dite_eq_left hc, dite_eq_left hd]
    exact congrArg Multiplicative.toAdd (map_mul (f.comp pr) ⟨c, hc⟩ ⟨d, hd⟩)
  · intro e c hc'
    rw [dite_eq_left (X.θ.normal_ker.conj_mem _ hc' e), dite_eq_left hc']
    have : pr (X.cj e ⟨c, hc'⟩) = pr ⟨c, hc'⟩ := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 (hNM _ (hcomm ⟨c, hc'⟩ e))
    change Multiplicative.toAdd (f (pr (X.cj e ⟨c, hc'⟩))) = _
    rw [this]
  · refine ⟨H, hH, fun c hc' hcH => ?_⟩
    rw [dite_eq_left hc']
    have : pr ⟨c, hc'⟩ = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right hcH)
    simp [y, this]
  · exact ⟨d, d.2, by rw [dite_eq_left d.2]; exact hx⟩
  · dsimp only
    rw [dite_eq_left (hle hcN)]
    have : pr ⟨c, hle hcN⟩ = 1 := (QuotientGroup.eq_one_iff _).2 (hNM _ hcN)
    simp [y, this]

variable {X : Completion Z} {q : ℕ}

namespace PQ

variable (P : PQ X q)

theorem nz (P : PQ X q) : NeZero q := ⟨Nat.Prime.ne_zero P.prime⟩

theorem one : P.χ 1 = 0 := by simpa using P.mul 1 (one_mem _) 1 (one_mem _)

theorem inv {c : X.E} (hc : c ∈ X.C) : P.χ c⁻¹ = -P.χ c := by
  have := P.mul c hc _ (inv_mem hc)
  rw [mul_inv_cancel, P.one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem pow {c : X.E} (hc : c ∈ X.C) (n : ℕ) : P.χ (c ^ n) = n * P.χ c := by
  induction n with
  | zero => simp [P.one]
  | succ n ih => rw [pow_succ, P.mul _ (pow_mem hc n) _ hc, ih]; push_cast; ring

theorem surj (t : ZMod q) : ∃ c ∈ X.C, P.χ c = t := by
  have := Fact.mk P.prime
  obtain ⟨c, hc, h⟩ := P.ne
  exact ⟨c ^ (t / P.χ c).val, pow_mem hc _, by
    rw [P.pow hc, ZMod.natCast_zmod_val, div_mul_cancel₀ _ h]⟩

/-- The kernel of `χ`, as a subgroup of `Ĝ`. -/
def ker : Subgroup X.E where
  carrier := {c | c ∈ X.C ∧ P.χ c = 0}
  one_mem' := ⟨one_mem _, P.one⟩
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨mul_mem ha hb, by rw [P.mul _ ha _ hb, ha', hb', add_zero]⟩
  inv_mem' := fun ⟨ha, ha'⟩ => ⟨inv_mem ha, by rw [P.inv ha, ha', neg_zero]⟩

theorem ker_le : P.ker ≤ X.C := fun _ h => h.1

instance : P.ker.Normal := ⟨fun c ⟨hc, h⟩ e =>
  ⟨X.θ.normal_ker.conj_mem _ hc e, by rw [P.conj e c hc, h]⟩⟩

/-- The central extension `Ĝ/N`. -/
abbrev Ext : Type := X.E ⧸ P.ker

/-- The projection `Ĝ → Ĝ/N`. -/
abbrev pr : X.E →* P.Ext := QuotientGroup.mk' P.ker

/-- The projection `Ĝ/N → G(𝔸_f)`. -/
def proj : P.Ext →* X.A := QuotientGroup.lift P.ker X.θ P.ker_le

@[simp] theorem proj_pr (e : X.E) : P.proj (P.pr e) = X.θ e := rfl

theorem pr_eq {c d : X.E} (hc : c ∈ X.C) (hd : d ∈ X.C) (h : P.χ c = P.χ d) :
    P.pr c = P.pr d :=
  QuotientGroup.eq.2 ⟨mul_mem (inv_mem hc) hd, by
    rw [P.mul _ (inv_mem hc) _ hd, P.inv hc, h, neg_add_cancel]⟩

theorem eq_of_pr_eq {c d : X.E} (hc : c ∈ X.C) (hd : d ∈ X.C) (h : P.pr c = P.pr d) :
    P.χ c = P.χ d := by
  have h' : P.χ (c⁻¹ * d) = 0 := (QuotientGroup.eq.1 h).2
  rwa [P.mul _ (inv_mem hc) _ hd, P.inv hc, neg_add_eq_zero] at h'

theorem pr_cen {c : X.E} (hc : c ∈ X.C) (e : P.Ext) : e * P.pr c = P.pr c * e := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective P.ker e
  have h := P.pr_eq (X.θ.normal_ker.conj_mem _ hc e) hc (P.conj e c hc)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The embedding of `𝔽_q` into `Ĝ/N`. -/
def emb (t : ZMod q) : P.Ext := P.pr (P.surj t).choose

theorem pr_eq_emb {c : X.E} (hc : c ∈ X.C) : P.pr c = P.emb (P.χ c) :=
  P.pr_eq hc (P.surj _).choose_spec.1 (P.surj _).choose_spec.2.symm

theorem emb_inj : Function.Injective P.emb := fun s t h => by
  have := P.eq_of_pr_eq (P.surj s).choose_spec.1 (P.surj t).choose_spec.1 h
  rwa [(P.surj s).choose_spec.2, (P.surj t).choose_spec.2] at this

/-- The cover of `G(𝔸_f)` cut out by `P`. -/
abbrev cov : Cov X.A P.Ext q where
  θ := P.proj
  ι := P.emb
  ι_add s t := by
    obtain ⟨hs, hs'⟩ := (P.surj s).choose_spec
    obtain ⟨ht, ht'⟩ := (P.surj t).choose_spec
    have := P.pr_eq_emb (mul_mem hs ht)
    rw [P.mul _ hs _ ht, hs', ht', map_mul] at this
    exact this.symm
  cen t e := P.pr_cen (P.surj t).choose_spec.1 e
  ι_inj := P.emb_inj
  θ_ι t := (MonoidHom.mem_ker (f := X.θ)).1 (P.surj t).choose_spec.1
  ker e he := by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective P.ker e
    exact ⟨_, (P.pr_eq_emb he).symm⟩
  surj g := let ⟨e, h⟩ := X.surjective_θ g; ⟨P.pr e, h⟩

/-- The global splitting. -/
abbrev gl : Z.G →* P.Ext := P.pr.comp X.ι

theorem θ_gl (g : Z.G) : P.cov.θ (P.gl g) = X.θ (X.ι g) := rfl

/-- An open subgroup of `Ĝ` meeting `C` inside `N`. -/
def op : Subgroup X.E := P.near.choose

theorem isOpen_op : IsOpen (P.op : Set X.E) := P.near.choose_spec.1

theorem op_ker {c : X.E} (hc : c ∈ X.C) (h : c ∈ P.op) : P.χ c = 0 :=
  P.near.choose_spec.2 c hc h

theorem exists_lev : ∃ n : ℕ, n ≠ 0 ∧ {x : X.A | ∀ v, Z.InKn v n (X.comp v x)} ⊆ X.θ '' P.op :=
  (X.basisA _).1 ((X.isOpenMap_θ _ P.isOpen_op).mem_nhds ⟨1, P.op.one_mem, map_one _⟩)

/-- A level over which the extension splits. -/
def lev : ℕ := P.exists_lev.choose

theorem lev_ne : P.lev ≠ 0 := P.exists_lev.choose_spec.1

/-- The splitting subgroup in `Ĝ/N`. -/
abbrev σ : Subgroup P.Ext := P.op.map P.pr

theorem inj_σ : P.cov.Inj P.σ := fun t => by
  rintro ⟨e, he, h⟩
  have hc : e ∈ X.C := (congrArg P.proj h).trans (P.surj t).choose_spec.1
  exact P.emb_inj (h.symm.trans ((P.pr_eq_emb hc).trans (congrArg _ (P.op_ker hc he))))

theorem exists_σ {a : X.A} (h : a ∈ X.Kn P.lev) : ∃ e ∈ P.σ, P.cov.θ e = a := by
  obtain ⟨e, he, rfl⟩ := P.exists_lev.choose_spec.2 h
  exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

theorem cm_eq_zero_of_lev {a b : X.A} (ha : a ∈ X.Kn P.lev) (hb : b ∈ X.Kn P.lev)
    (h : Commute a b) : P.cov.cm a b = 0 := by
  obtain ⟨e, he, rfl⟩ := P.exists_σ ha
  obtain ⟨f, hf, rfl⟩ := P.exists_σ hb
  exact P.inj_σ.cm_eq_zero he hf h

/-- If the global splitting agrees with the splitting over `K(l)`, the extension is
absurd. -/
theorem false_of_mem_σ (hA : X.Api) {l : ℕ} (hl : l ≠ 0)
    (h : ∀ g : Z.G, X.θ (X.ι g) ∈ X.Kn l → P.gl g ∈ P.σ) : False := by
  obtain ⟨c, hc, hne⟩ := P.ne
  obtain ⟨K, hK, hKo, -⟩ := hA.subgroup l hl
  have hO : IsOpen ((P.ker ⊔ P.op : Subgroup X.E) : Set X.E) :=
    Subgroup.isOpen_mono le_sup_right P.isOpen_op
  have hsub : ((K.comap X.θ : Subgroup X.E) : Set X.E) ∩ Set.range X.ι ⊆
      ((P.ker ⊔ P.op : Subgroup X.E) : Set X.E) := by
    rintro _ ⟨hgU, g, rfl⟩
    have hg : X.θ (X.ι g) ∈ X.Kn l := by rw [← hK]; exact hgU
    obtain ⟨e, he, hθ⟩ := h g hg
    have : e⁻¹ * X.ι g ∈ P.ker := QuotientGroup.eq.1 hθ
    simpa using mul_mem (Subgroup.mem_sup_right he) (Subgroup.mem_sup_left this)
  have hcU : c ∈ ((K.comap X.θ : Subgroup X.E) : Set X.E) := by
    change X.θ c ∈ K
    rw [MonoidHom.mem_ker.1 hc]; exact one_mem _
  have := closure_minimal hsub ((P.ker ⊔ P.op).isClosed_of_isOpen hO)
    (X.dense_ι.open_subset_closure_inter (hKo.preimage X.continuous_θ) hcU)
  obtain ⟨n, hn, e, he, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 this
  have heC : e ∈ X.C := (mul_mem_cancel_left (P.ker_le hn)).1 hc
  exact hne (by rw [P.mul _ (P.ker_le hn) _ heC, hn.2, P.op_ker heC he, add_zero])

end PQ

end CountCover.Mt

end
end
