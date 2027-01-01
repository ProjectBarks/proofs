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

public import FunctionFieldKernel.Crit.Words.Family

/-!
# Transport of the factors of a nonabelian layer

An extension `θ : E → A` with a family of quotients `f i : ker θ → Φ` permuted by `A`,
the calculus of the automorphisms carrying one factor to another, and the subgroup of
elements of `A` acting innerly at a given factor.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open scoped Topology

namespace LayerWindow

open Crit Crit.Words MulAut

noncomputable section

/-- Conjugation on the kernel. -/
def cj {E A : Type} [Group E] [Group A] (θ : E →* A) (e : E) (c : θ.ker) : θ.ker :=
  ⟨e * c * e⁻¹, θ.normal_ker.conj_mem _ c.2 e⟩

section Cj

variable {E A : Type} [Group E] [Group A] {θ : E →* A}

theorem cj_mul (e e' : E) (c : θ.ker) : cj θ (e * e') c = cj θ e (cj θ e' c) :=
  Subtype.ext (by simp only [cj]; group)

theorem cj_one (c : θ.ker) : cj θ 1 c = c := Subtype.ext (by simp [cj])

theorem cj_coe (d c : θ.ker) : cj θ d c = d * c * d⁻¹ := rfl

theorem theta_coe (d : θ.ker) : θ d = 1 := d.2

end Cj

/-- A nonabelian layer of the kernel of `θ : E → A`. -/
structure Lyr (E A : Type) [Group E] [Group A] where
  θ : E →* A
  surj : Function.Surjective θ
  Φ : Type
  [grp : Group Φ]
  [fin : Fintype Φ]
  [simple : IsSimpleGroup Φ]
  nonab : ∃ a b : Φ, a * b ≠ b * a
  I : Type
  [act : MulAction A I]
  i₀ : I
  f : I → θ.ker →* Φ
  joint : ∀ J : Finset I, Function.Surjective fun (c : θ.ker) (i : J) => f i c
  α : E → I → MulAut Φ
  α_spec : ∀ e i c, f (θ e • i) (cj θ e c) = α e i (f i c)

attribute [instance] Lyr.grp Lyr.fin Lyr.simple Lyr.act

variable {E A : Type} [Group E] [Group A]

namespace Lyr

variable (L : Lyr E A)

theorem f_surj (i : L.I) : Function.Surjective (L.f i) := fun a => by
  classical
  obtain ⟨c, hc⟩ := L.joint {i} fun _ => a
  exact ⟨c, congrFun hc ⟨i, Finset.mem_singleton_self i⟩⟩

/-- Conjugation by `e` carries the factor `i` to the factor `j` through `α`. -/
def Carries (e : E) (i j : L.I) (α : MulAut L.Φ) : Prop :=
  L.θ e • i = j ∧ ∀ c, L.f j (cj L.θ e c) = α (L.f i c)

variable {L}

theorem carries_of_eq (e : E) {i j : L.I} (h : L.θ e • i = j) : L.Carries e i j (L.α e i) :=
  h ▸ ⟨rfl, L.α_spec e i⟩

namespace Carries

variable {e e' : E} {i j k : L.I} {α β : MulAut L.Φ}

theorem one (i : L.I) : L.Carries 1 i i 1 := ⟨by simp, fun c => by rw [cj_one]; rfl⟩

theorem mul (h : L.Carries e j k α) (h' : L.Carries e' i j β) :
    L.Carries (e * e') i k (α * β) :=
  ⟨by rw [map_mul, mul_smul, h'.1, h.1], fun c => by rw [cj_mul, h.2, h'.2]; rfl⟩

theorem inv (h : L.Carries e i j α) : L.Carries e⁻¹ j i α⁻¹ := by
  refine ⟨by rw [← h.1, map_inv, inv_smul_smul], fun c => ?_⟩
  have := h.2 (cj L.θ e⁻¹ c)
  rw [← cj_mul, mul_inv_cancel, cj_one] at this
  rw [this]
  simp

theorem unique (h : L.Carries e i j α) (h' : L.Carries e i j β) : α = β := by
  ext a
  obtain ⟨c, rfl⟩ := L.f_surj i a
  rw [← h.2, h'.2]

theorem alpha_eq (h : L.Carries e i i α) : L.α e i = α := (carries_of_eq e h.1).unique h

theorem pow (h : L.Carries e i i α) (n : ℕ) : L.Carries (e ^ n) i i (α ^ n) := by
  induction n with
  | zero => simpa using one (L := L) i
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem coe (d : L.θ.ker) (i : L.I) : L.Carries d i i (conj (L.f i d)) :=
  ⟨by rw [theta_coe, one_smul], fun c => by rw [cj_coe]; simp⟩

end Carries

variable (L)

/-- The elements of `E` acting innerly at `i`. -/
def innerE (i : L.I) : Subgroup E where
  carrier := {e | ∃ a, L.Carries e i i (conj a)}
  one_mem' := ⟨1, by rw [map_one]; exact Carries.one i⟩
  mul_mem' := by
    rintro e e' ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul]; exact ha.mul hb⟩
  inv_mem' := by
    rintro e ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [map_inv]; exact ha.inv⟩

/-- The elements of `A` acting innerly at `i`. -/
def innerAt (i : L.I) : Subgroup A := (L.innerE i).map L.θ

variable {L}

theorem mem_innerAt {e : E} {i : L.I} :
    L.θ e ∈ L.innerAt i ↔ ∃ a, L.Carries e i i (conj a) := by
  refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
  rintro ⟨e', ⟨a, ha⟩, he⟩
  have hd : e * e'⁻¹ ∈ L.θ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have := (Carries.coe (L := L) ⟨_, hd⟩ i).mul ha
  rw [inv_mul_cancel_right, ← map_mul] at this
  exact ⟨_, this⟩

theorem fix_of_innerAt {x : A} {i : L.I} (h : x ∈ L.innerAt i) : x • i = i := by
  obtain ⟨e, ⟨_, he⟩, rfl⟩ := h
  exact he.1

/-- Innerness is transported along the action. -/
theorem conj_mem_innerAt (y : A) {x : A} {i : L.I} (h : x ∈ L.innerAt i) :
    y * x * y⁻¹ ∈ L.innerAt (y • i) := by
  obtain ⟨e, ⟨a, ha⟩, rfl⟩ := h
  obtain ⟨g, rfl⟩ := L.surj y
  have hc := carries_of_eq (L := L) g (i := i) rfl
  have := (hc.mul ha).mul hc.inv
  rw [mul_conj_eq, mul_inv_cancel_right] at this
  exact ⟨_, ⟨_, this⟩, by simp⟩

/-- The `|Aut Φ|`-th power of an element fixing `i` acts innerly at `i`. -/
theorem pow_mem_innerAt {x : A} {i : L.I} (h : x • i = i) :
    x ^ Nat.card (MulAut L.Φ) ∈ L.innerAt i := by
  obtain ⟨e, rfl⟩ := L.surj x
  have := (carries_of_eq (L := L) e h).pow (Nat.card (MulAut L.Φ))
  rw [pow_card_eq_one'] at this
  exact ⟨_, ⟨1, by rw [map_one]; exact this⟩, map_pow _ _ _⟩

/-- Elements fixing `i` normalize the elements acting innerly at `i`. -/
theorem conj_mem_innerAt_self {x y : A} {i : L.I} (hy : y • i = i) (h : x ∈ L.innerAt i) :
    y * x * y⁻¹ ∈ L.innerAt i := hy ▸ conj_mem_innerAt y h

/-- The subgroup acting innerly at `i` has index at most `|Aut Φ|` in any group fixing `i`. -/
theorem relIndex_innerAt_le {G : Type} [Group G] (φ : G →* A) (H : Subgroup G) {i : L.I}
    (hH : ∀ g ∈ H, φ g • i = i) :
    ((L.innerAt i).comap φ).relIndex H ≤ Nat.card (MulAut L.Φ) := by
  have := finite_mulAut L.Φ
  let lift : H → E := fun g => (L.surj (φ g)).choose
  have hl : ∀ g : H, L.θ (lift g) = φ g := fun g => (L.surj (φ g)).choose_spec
  have hc : ∀ g : H, L.Carries (lift g) i i (L.α (lift g) i) := fun g =>
    carries_of_eq _ (by rw [hl]; exact hH _ g.2)
  refine Nat.card_le_card_of_injective
    (fun q : H ⧸ ((L.innerAt i).comap φ).subgroupOf H => L.α (lift q.out) i) ?_
  intro q r hqr
  have hqr' : L.α (lift q.out) i = L.α (lift r.out) i := hqr
  rw [← q.out_eq', ← r.out_eq']
  refine QuotientGroup.eq.2 ?_
  have := (hc q.out).inv.mul (hc r.out)
  rw [hqr', inv_mul_cancel] at this
  refine ⟨_, ⟨1, by rw [map_one]; exact this⟩, ?_⟩
  rw [map_mul, map_inv, hl, hl]
  simp

/-! ### Continuity -/

variable (L) [TopologicalSpace E] [IsTopologicalGroup E]

omit [IsTopologicalGroup E] in
theorem innerAt_mem_nhds [TopologicalSpace A] (hopen : IsOpenMap L.θ)
    (h : ∀ᶠ e in 𝓝 (1 : E), L.θ e • L.i₀ = L.i₀ ∧
      L.α e L.i₀ ∈ (MulAut.conj : L.Φ →* MulAut L.Φ).range) :
    (L.innerAt L.i₀ : Set A) ∈ 𝓝 (1 : A) := by
  have h' : (L.innerE L.i₀ : Set E) ∈ 𝓝 (1 : E) := by
    filter_upwards [h] with e ⟨he, a, ha⟩
    exact ⟨a, by rw [ha]; exact carries_of_eq e he⟩
  have := hopen.image_mem_nhds h'
  rwa [map_one] at this

/-- Elements near `1` act trivially at any point of the orbit of `i₀`. -/
theorem eventually_trivial (hC : IsCompact (L.θ.ker : Set E))
    (hf : ∀ i, IsOpen ((L.f i).ker : Set L.θ.ker))
    (hstab : IsOpen {e : E | L.θ e • L.i₀ = L.i₀}) (y : A) :
    ∀ᶠ e in 𝓝 (1 : E), L.Carries e (y • L.i₀) (y • L.i₀) 1 := by
  set i := y • L.i₀
  have : CompactSpace L.θ.ker := isCompact_iff_compactSpace.1 hC
  have hcont : Continuous fun p : E × L.θ.ker => cj L.θ p.1 p.2 * p.2⁻¹ := by
    refine Continuous.mul (Continuous.subtype_mk ?_ _) continuous_snd.inv
    fun_prop
  have hopen : IsOpen {p : E × L.θ.ker | cj L.θ p.1 p.2 * p.2⁻¹ ∈ (L.f i).ker} :=
    (hf i).preimage hcont
  obtain ⟨U, W, hU, -, h1U, hW, hUW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : E))) isCompact_univ hopen (by
      rintro ⟨e, c⟩ ⟨he, -⟩
      obtain rfl : e = 1 := he
      simp [cj_one])
  obtain ⟨g, rfl⟩ := L.surj y
  have hfix : ∀ᶠ e in 𝓝 (1 : E), L.θ e • i = i := by
    have hc : Continuous fun e : E => g⁻¹ * e * g :=
      (continuous_const.mul continuous_id).mul continuous_const
    filter_upwards [(hstab.preimage hc).mem_nhds (x := 1) (by simp)] with e he
    have he' : L.θ (g⁻¹ * e * g) • L.i₀ = L.i₀ := he
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at he'
    exact he'
  filter_upwards [hfix, hU.mem_nhds (h1U rfl)] with e he heU
  refine ⟨he, fun c => ?_⟩
  have : cj L.θ e c * c⁻¹ ∈ (L.f i).ker :=
    hUW (Set.mk_mem_prod (a := e) (b := c) heU (hW trivial))
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  exact this

end Lyr

end

end LayerWindow
