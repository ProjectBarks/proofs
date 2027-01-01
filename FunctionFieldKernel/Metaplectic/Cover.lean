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

public import FunctionFieldKernel.Metaplectic.Reduce
public import FunctionFieldKernel.Group.Extra
public import FunctionFieldKernel.Group.Reduction

/-!
# The quotient cover of prime order

A `PrimeQuot X q` cuts out a central extension `Ĝ/N → G(A_S)` by `𝔽_q`, split over `G(k)`
and over `K(lev)`. We package it as a `Cover` and collect the calculus of such covers.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore KernelCore.Group Inputs
open scoped Topology

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Metaplectic

noncomputable section

/-! ## Calculus in a cover -/

namespace Cv

variable {G A : Type} [Group G] [Group A] {q : ℕ} (C : Cover G A q)

@[simp] theorem ι_zero : C.ι 0 = 1 := by
  have := C.ι_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem ι_neg (a : ZMod q) : C.ι (-a) = (C.ι a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← C.ι_add, neg_add_cancel, ι_zero])

theorem ι_ι (a b : ZMod q) (e : C.E) : C.ι a * (C.ι b * e) = C.ι (a + b) * e := by
  rw [C.ι_add, mul_assoc]

theorem mul_ι (a : ZMod q) (e f : C.E) : e * (C.ι a * f) = C.ι a * (e * f) := by
  rw [← mul_assoc, C.cen, mul_assoc]

variable {C}

theorem exists_ι {e f : C.E} (h : C.θ e = C.θ f) : ∃ a, e = C.ι a * f := by
  obtain ⟨a, ha⟩ := C.ker (e * f⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

theorem eq_of_mem_σ {e f : C.E} (h : C.θ e = C.θ f) (he : e ∈ C.σ) (hf : f ∈ C.σ) : e = f := by
  obtain ⟨a, rfl⟩ := exists_ι h
  rw [C.σ_inj a ((mul_mem_cancel_right hf).1 he), ι_zero, one_mul]

theorem eq_zero_of_mem_σ {a : ZMod q} {f : C.E} (h : C.ι a * f ∈ C.σ) (hf : f ∈ C.σ) : a = 0 :=
  C.σ_inj a ((mul_mem_cancel_right hf).1 h)

open Classical in
variable (C) in
/-- The `a` with `e = ι a * f`. -/
def df (e f : C.E) : ZMod q := if h : ∃ a, e = C.ι a * f then h.choose else 0

theorem df_spec {e f : C.E} (h : C.θ e = C.θ f) : e = C.ι (df C e f) * f := by
  have h' := exists_ι h
  rw [df, dite_eq_left h']; exact h'.choose_spec

theorem df_eq {e f : C.E} {a : ZMod q} (h : e = C.ι a * f) : df C e f = a := by
  have h' : ∃ a, e = C.ι a * f := ⟨a, h⟩
  rw [df, dite_eq_left h']
  exact C.ι_inj (mul_right_cancel (h'.choose_spec.symm.trans h))

variable (C)

/-- A chosen lift. -/
def lf (g : G) : C.E := (C.surj g).choose

theorem θ_lf (g : G) : C.θ (lf C g) = C.j g := (C.surj g).choose_spec

/-- The commutator of a lift of `g` with `f`. -/
def cm (g : G) (f : C.E) : ZMod q := df C (lf C g * f) (f * lf C g)

variable {C}

theorem cm_spec {g : G} {f : C.E} (hf : Commute (C.j g) (C.θ f)) :
    lf C g * f = C.ι (cm C g f) * (f * lf C g) :=
  df_spec (by rw [map_mul, map_mul, θ_lf]; exact hf.eq)

theorem commute_of_nofin [NeZero q] (hG : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤) {f : C.E}
    (hf : ∀ g, Commute (C.j g) (C.θ f)) {g : G} {e : C.E} (he : C.θ e = C.j g) :
    Commute e f := by
  have hmul : ∀ g h, cm C g f + cm C h f = cm C (g * h) f := fun g h => by
    obtain ⟨a, ha⟩ := exists_ι (e := lf C g * lf C h) (f := lf C (g * h))
      (by rw [map_mul, θ_lf, θ_lf, θ_lf, map_mul])
    have h1 : lf C g * lf C h * f = C.ι (cm C g f + cm C h f) * (f * (lf C g * lf C h)) := by
      rw [mul_assoc, cm_spec (hf h), mul_ι, ← mul_assoc (lf C g), cm_spec (hf g), mul_assoc,
        ι_ι, mul_assoc, add_comm]
    rw [ha, mul_assoc, cm_spec (hf (g * h)), ι_ι, mul_ι C a f, ι_ι,
      add_comm (cm C g f + cm C h f)] at h1
    exact add_left_cancel (C.ι_inj (mul_right_cancel h1)).symm
  let φ : G →* Multiplicative (ZMod q) := MonoidHom.mk' (fun g => Multiplicative.ofAdd (cm C g f))
    fun g h => (hmul g h).symm
  have h0 : cm C g f = 0 :=
    (show g ∈ φ.ker from hG φ.ker inferInstance ▸ Subgroup.mem_top g)
  obtain ⟨a, rfl⟩ := exists_ι (he.trans (θ_lf C g).symm)
  have h2 := cm_spec (hf g)
  rw [h0, ι_zero, one_mul] at h2
  exact Commute.mul_left (C.cen a f).symm h2

end Cv

/-! ## The quotient -/

variable {Z : Setup} {X : Completion Z} {q : ℕ}

namespace PrimeQuot

variable (P : PrimeQuot X q)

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
abbrev π : X.E →* P.Ext := QuotientGroup.mk' P.ker

/-- The projection `Ĝ/N → G(A_S)`. -/
def proj : P.Ext →* X.A := QuotientGroup.lift P.ker X.θ P.ker_le

@[simp] theorem proj_π (e : X.E) : P.proj (P.π e) = X.θ e := rfl

theorem π_eq {c d : X.E} (hc : c ∈ X.C) (hd : d ∈ X.C) (h : P.χ c = P.χ d) :
    P.π c = P.π d :=
  QuotientGroup.eq.2 ⟨mul_mem (inv_mem hc) hd, by
    rw [P.mul _ (inv_mem hc) _ hd, P.inv hc, h, neg_add_cancel]⟩

theorem eq_of_π_eq {c d : X.E} (hc : c ∈ X.C) (hd : d ∈ X.C) (h : P.π c = P.π d) :
    P.χ c = P.χ d := by
  have h' : P.χ (c⁻¹ * d) = 0 := (QuotientGroup.eq.1 h).2
  rwa [P.mul _ (inv_mem hc) _ hd, P.inv hc, neg_add_eq_zero] at h'

theorem π_cen {c : X.E} (hc : c ∈ X.C) (e : P.Ext) : e * P.π c = P.π c * e := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective P.ker e
  have h := P.π_eq (X.θ.normal_ker.conj_mem _ hc e) hc (P.conj e c hc)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The embedding of `𝔽_q` into `Ĝ/N`. -/
def emb (t : ZMod q) : P.Ext := P.π (P.surj t).choose

theorem π_eq_emb {c : X.E} (hc : c ∈ X.C) : P.π c = P.emb (P.χ c) :=
  P.π_eq hc (P.surj _).choose_spec.1 (P.surj _).choose_spec.2.symm

theorem emb_inj : Function.Injective P.emb := fun s t h => by
  have := P.eq_of_π_eq (P.surj s).choose_spec.1 (P.surj t).choose_spec.1 h
  rwa [(P.surj s).choose_spec.2, (P.surj t).choose_spec.2] at this

/-- An open subgroup of `Ĝ` meeting `C` inside `N`. -/
def op : Subgroup X.E := P.near.choose

theorem isOpen_op : IsOpen (P.op : Set X.E) := P.near.choose_spec.1

theorem op_ker {c : X.E} (hc : c ∈ X.C) (h : c ∈ P.op) : P.χ c = 0 :=
  P.near.choose_spec.2 c hc h

/-- A level over which the extension splits. -/
def lev : Z.Lev := ((X.basisA _).1 ((X.isOpenMap_θ _ P.isOpen_op).mem_nhds
  ⟨1, P.op.one_mem, map_one _⟩)).choose

theorem exists_op {a : X.A} (h : a ∈ Kl X P.lev) : ∃ e ∈ P.op, X.θ e = a :=
  ((X.basisA _).1 ((X.isOpenMap_θ _ P.isOpen_op).mem_nhds
    ⟨1, P.op.one_mem, map_one _⟩)).choose_spec (mem_Kl.1 h)

/-- The cover of `G(A_S)` cut out by `P`, pulled back along `j`. -/
abbrev cover {G : Type} [Group G] (j : G →* X.A) (hj : Function.Injective j) : Cover G X.A q where
  E := P.Ext
  θ := P.proj
  j := j
  j_inj := hj
  ι := P.emb
  ι_add s t := by
    obtain ⟨hs, hs'⟩ := (P.surj s).choose_spec
    obtain ⟨ht, ht'⟩ := (P.surj t).choose_spec
    have := P.π_eq_emb (mul_mem hs ht)
    rw [P.mul _ hs _ ht, hs', ht', map_mul] at this
    exact this.symm
  cen t e := P.π_cen (P.surj t).choose_spec.1 e
  ι_inj := P.emb_inj
  θ_ι t := (MonoidHom.mem_ker (f := X.θ)).1 (P.surj t).choose_spec.1
  ker e he := by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective P.ker e
    exact ⟨_, (P.π_eq_emb he).symm⟩
  surj g := let ⟨e, h⟩ := X.surjective_θ (j g); ⟨P.π e, h⟩
  σ := P.op.map P.π
  σ_inj t := by
    rintro ⟨e, he, h⟩
    have hc : e ∈ X.C := (congrArg P.proj h).trans (P.surj t).choose_spec.1
    exact P.emb_inj (h.symm.trans ((P.π_eq_emb hc).trans (congrArg _ (P.op_ker hc he))))

theorem cover_σ {a : X.A} (h : a ∈ Kl X P.lev) :
    ∃ e ∈ P.op.map P.π, P.proj e = a := by
  obtain ⟨e, he, rfl⟩ := P.exists_op h
  exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

/-- If the global splitting agrees with the splitting over `K(l)`, the extension is
absurd. -/
theorem false_of_mem_σ (l : Z.Lev)
    (h : ∀ g : Z.G, X.θ (X.ι g) ∈ Kl X l → P.π (X.ι g) ∈ P.op.map P.π) : False := by
  obtain ⟨c, hc, hne⟩ := P.ne
  have hO : IsOpen ((P.ker ⊔ P.op : Subgroup X.E) : Set X.E) :=
    Subgroup.isOpen_mono le_sup_right P.isOpen_op
  have hsub : ((Kl X l).comap X.θ : Set X.E) ∩ Set.range X.ι ⊆
      ((P.ker ⊔ P.op : Subgroup X.E) : Set X.E) := by
    rintro _ ⟨hgU, g, rfl⟩
    obtain ⟨e, he, hθ⟩ := h g hgU
    have : e⁻¹ * X.ι g ∈ P.ker := QuotientGroup.eq.1 hθ
    simpa using mul_mem (Subgroup.mem_sup_right he) (Subgroup.mem_sup_left this)
  have hcU : c ∈ ((Kl X l).comap X.θ : Set X.E) := by
    change X.θ c ∈ Kl X l
    rw [MonoidHom.mem_ker.1 hc]; exact one_mem _
  have := closure_minimal hsub ((P.ker ⊔ P.op).isClosed_of_isOpen hO)
    (X.dense_ι.open_subset_closure_inter (isOpen_Khat l) hcU)
  obtain ⟨n, hn, e, he, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 this
  have heC : e ∈ X.C := (mul_mem_cancel_left (P.ker_le hn)).1 hc
  exact hne (by rw [P.mul _ (P.ker_le hn) _ heC, hn.2, P.op_ker heC he, add_zero])

end PrimeQuot

end

end Metaplectic
