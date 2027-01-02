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

public import SuperApproximation.SumProduct.CardInterface
public import SuperApproximation.Local.Progressions

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Calculus Calculus.Ad
open Shared (PMat LieModel Model sumProd)
open SuperApproximation (gen)
open scoped TensorProduct NumberField
open Module (finrank)

/-! # Progressions of scalars from `SumProdCardC` -/

section One
variable {p : ℕ} [hp : Fact p.Prime] {𝔤 : LieModel} {c : ℕ}

/-- The local field of a component. -/
abbrev LF (κ : Comp p 𝔤) : Type := (kdec p (𝔤.K κ.i)).L κ.k

/-- Its embedding. -/
abbrev emb (κ : Comp p 𝔤) : LF κ →ₗ[ℚ_[p]] PMat p 𝔤.D := (kemb κ.i).ι p κ.k

variable (κ : Comp p 𝔤)

theorem emb_mul (x y : LF κ) : emb κ (x * y) = emb κ x * emb κ y := KEmb.ι_mul _ _ _

theorem emb_inj : Function.Injective (emb κ) := fun x y h =>
  (kdec p (𝔤.K κ.i)).inc_inj κ.k ((kemb κ.i).φ_inj h)

theorem emb_loc (x : LF κ) : κ.Loc (emb κ x) := κ.loc_ι x

theorem lf_finrank : finrank ℚ_[p] (LF κ) ≤ finrank ℚ (𝔤.K κ.i) := by
  have h : finrank ℚ_[p] (KA p (𝔤.K κ.i)) = finrank ℚ (𝔤.K κ.i) := Module.finrank_baseChange
  rw [← h]
  exact LinearMap.finrank_le_finrank_of_injective ((kdec p (𝔤.K κ.i)).inc_inj κ.k)

/-- The element of the local field. -/
def unemb (z : PMat p 𝔤.D) : LF κ := Function.invFun (emb κ) z

theorem emb_unemb {z : PMat p 𝔤.D} (hz : κ.Loc z) : emb κ (unemb κ z) = z :=
  Function.invFun_eq (κ.exists_loc hz)

variable {κ}

theorem sn_le_of_dp (G : Good 𝔤 c p) {x : LF κ} {j : ℤ} (hx : Dp j (emb κ x)) :
    sn p x ≤ (p : ℝ) ^ (-(j - c)) := by
  obtain ⟨r, hr, e⟩ := G.coord κ.i j _ (emb_loc κ x).1 hx
  let o : KI (𝔤.K κ.i) → LF κ := fun l => (kdec p (𝔤.K κ.i)).pr κ.k (1 ⊗ₜ (ob (𝔤.K κ.i) l : 𝔤.K κ.i))
  have ex : x = ∑ l, r l • o l := by
    apply emb_inj κ
    rw [← (emb_loc κ x).2, ← e, mul_sum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, map_smul]
    congr 1
    have := (kemb κ.i).ι_mul_φ (k := κ.k) 1 (1 ⊗ₜ (ob (𝔤.K κ.i) l : 𝔤.K κ.i))
    rwa [one_mul, KEmb.φ_tmul] at this
  rw [ex]
  refine sum_induction _ (fun y : LF κ => sn p y ≤ (p : ℝ) ^ (-(j - c)))
    (fun _ _ => sn_add_le) ?_ fun l _ => ?_
  · simp only [sn, spectralNorm_zero]; positivity
  · rw [sn_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((kdec p (𝔤.K κ.i)).sn_ob κ.k l)).trans (hr l)

theorem dp_of_sn_le (G : Good 𝔤 c p) {x : LF κ} {i : ℤ} (hx : sn p x ≤ (p : ℝ) ^ (-i)) :
    Dp (i - 2 * c) (emb κ x) := by
  by_contra hc
  obtain ⟨b, hb⟩ := Dp.exists_bound (emb κ x)
  obtain ⟨v, -, hv, -, hv'⟩ := exists_dp_cap hb hc
  obtain ⟨w, hw, hxw, hwd⟩ := G.inv κ v _ (emb_loc κ x) hv'
  obtain ⟨y, rfl⟩ := κ.exists_loc hw
  have hxy : x * y = 1 := emb_inj κ (by rw [emb_mul]; exact hxw)
  have h1 := sn_le_of_dp G hwd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 : sn p (x * y) ≤ (p : ℝ) ^ (-i + -(-v - c - c)) := by
    rw [sn_mul, zpow_add₀ hp0.ne']
    exact mul_le_mul hx h1 (sn_nonneg _) (by positivity)
  rw [hxy, sn_one] at h2
  have h3 : (p : ℝ) ^ (-i + -(-v - c - c)) < (p : ℝ) ^ (0 : ℤ) :=
    zpow_lt_zpow_right₀ hp1 (by omega)
  rw [zpow_zero] at h3
  linarith

theorem dp_of_pdeep (G : Good 𝔤 c p) {x : LF κ} {n : ℕ} (hx : PDeep p n x) :
    Dp (n - 2 * c) (emb κ x) := dp_of_sn_le G hx

theorem pdeep_of_dp (G : Good 𝔤 c p) {x : LF κ} {n : ℕ} (hx : Dp (n + c) (emb κ x)) :
    PDeep p n x := by
  have := sn_le_of_dp G hx
  rwa [add_sub_cancel_right] at this

variable {G' : Type} {n₂ n₃ : ℕ}

theorem emb_lprod (L : List (LF κ)) : emb κ (lprod 1 L) = lprod κ.e (L.map (emb κ)) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons, lprod_cons, lprod_cons, emb_mul, ih]

theorem emb_sp (f : G' → LF κ) (a : Fin n₃ → Fin n₂ → G') :
    emb κ (SEx.sp 1 f a) = SEx.sp κ.e (fun g => emb κ (f g)) a := by
  simp only [SEx.sp, map_sum, emb_lprod, List.map_ofFn, Function.comp_def]

theorem sp_congr {R : Type*} [Mul R] [AddCommMonoid R] (e : R) {f g : G' → R}
    {a : Fin n₃ → Fin n₂ → G'} (h : ∀ i j, f (a i j) = g (a i j)) : SEx.sp e f a = SEx.sp e g a := by
  simp only [SEx.sp, h]

/-- The output on one component. -/
def OneOut (κ : Comp p 𝔤) (ξ : G' → PMat p 𝔤.D) (E : ℤ → SEx G' n₂ n₃) (g b : ℤ)
    (τ : PMat p 𝔤.D) (σ β : ℤ) : Prop :=
  κ.Loc τ ∧ 0 ≤ σ ∧ Dp σ τ ∧ ¬ Dp (σ + 1) τ ∧ σ + g ≤ β ∧ β ≤ b ∧
    ∀ z, Dp β ((E z).ev κ.e ξ - z • τ)

theorem emb_ev {ξ : G' → PMat p 𝔤.D} (E : SEx G' n₂ n₃) (hE : E.All fun g => κ.Loc (ξ g)) :
    E.ev κ.e ξ = emb κ (E.ev 1 fun g => unemb κ (ξ g)) := by
  unfold SEx.ev
  rw [map_sub, emb_sp, emb_sp,
    sp_congr κ.e (f := ξ) (g := fun g => emb κ (unemb κ (ξ g))) (a := E.u)
      fun i j => (emb_unemb κ (hE i j).1).symm,
    sp_congr κ.e (f := ξ) (g := fun g => emb κ (unemb κ (ξ g))) (a := E.w)
      fun i j => (emb_unemb κ (hE i j).2).symm]

theorem dp_lprod {i : ℤ} (hi : 0 ≤ i) {L : List (PMat p 𝔤.D)} (hL : L ≠ [])
    (h : ∀ x ∈ L, Dp i x ∧ κ.Loc x) : Dp i (lprod κ.e L) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x L ih =>
    obtain ⟨hx, hx'⟩ := h x List.mem_cons_self
    rw [lprod_cons]
    rcases eq_or_ne L [] with rfl | hne
    · rwa [lprod_nil, hx'.fix']
    · exact hx.mul' (ih hne fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega)

theorem dp_ev {i : ℤ} (hi : 0 ≤ i) (hn : 0 < n₂) {ξ : G' → PMat p 𝔤.D} (E : SEx G' n₂ n₃)
    (hE : E.All fun g => Dp i (ξ g) ∧ κ.Loc (ξ g)) : Dp i (E.ev κ.e ξ) := by
  have key : ∀ a : Fin n₃ → Fin n₂ → G', (∀ l j, Dp i (ξ (a l j)) ∧ κ.Loc (ξ (a l j))) →
      Dp i (SEx.sp κ.e ξ a) := fun a ha => Dp.sum fun l _ =>
    dp_lprod hi (by simp; omega) fun x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact ha l j
  exact (key _ fun l j => (hE l j).1).sub (key _ fun l j => (hE l j).2)

theorem emb_spec (G : Good 𝔤 c p) {ξ : G' → PMat p 𝔤.D} {E : SEx G' n₂ n₃}
    (hE : E.All fun g => κ.Loc (ξ g)) {t : LF κ} {n : ℕ} {z : ℤ}
    (hz : PDeep p n ((z : LF κ) * t - E.ev 1 fun g => unemb κ (ξ g))) :
    Dp (n - 2 * c) (E.ev κ.e ξ - z • emb κ t) := by
  have e : E.ev κ.e ξ - z • emb κ t =
      emb κ (E.ev 1 (fun g => unemb κ (ξ g)) - (z : LF κ) * t) := by
    rw [emb_ev E hE, map_sub (emb κ), ← zsmul_eq_mul, map_zsmul (emb κ)]
  rw [e]
  have h := dp_of_pdeep G hz
  rw [map_sub] at h
  rw [map_sub]
  exact h.symm

theorem exists_oneOut (G : Good 𝔤 c p) (hn : 0 < n₂) {ξ : G' → PMat p 𝔤.D}
    {E : ℤ → SEx G' n₂ n₃} (hE : ∀ z, (E z).All fun g => Dp 0 (ξ g) ∧ κ.Loc (ξ g))
    {t : LF κ} {s n : ℕ} {g b : ℤ}
    (h2 : ¬ PDeep p (s + 1) t) (hg : s + 3 * c + g ≤ n) (hg0 : 0 ≤ g) (hb : (n : ℤ) ≤ b)
    (hz : ∀ z : ℤ, PDeep p n ((z : LF κ) * t - (E z).ev 1 fun g => unemb κ (ξ g))) :
    ∃ τ σ β, OneOut κ ξ E g b τ σ β := by
  have spec : ∀ z, Dp (n - 2 * c) ((E z).ev κ.e ξ - z • emb κ t) := fun z =>
    emb_spec G ((hE z).mono fun _ h => h.2) (hz z)
  have d0 : Dp 0 (emb κ t) := by
    have := (spec 1).symm.mono (j := 0) (by omega)
    rw [one_smul] at this
    exact this.of_sub (dp_ev le_rfl hn _ (hE 1))
  have d1 : ¬ Dp (s + 1 + c) (emb κ t) := fun h => h2 (pdeep_of_dp G (by exact_mod_cast h))
  obtain ⟨σ, hσ, hσ', dσ, ndσ⟩ := exists_dp_cap d0 d1
  exact ⟨_, σ, n - 2 * c, emb_loc κ t, hσ, dσ, ndσ, by omega, by omega, spec⟩

end One

/-- The conclusion of `SumProdCardC` for fixed parameters. -/
def CardAt (D Lw : ℕ) (δ τ W₀ : ℝ) (k C₁ C₂ C₃ : ℕ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (L : Fin m → Type) [∀ i, Field (L i)]
      [∀ i, Algebra ℚ_[p i] (L i)] [∀ i, FiniteDimensional ℚ_[p i] (L i)] (u : Fin m → ℕ),
      Function.Injective p → (∀ i, finrank ℚ_[p i] (L i) ≤ D) → (∀ i, 1 ≤ u i) →
      W₀ ≤ ∑ i, (u i : ℝ) * Real.log (p i) →
    ∀ (Ω : Type) [Fintype Ω] (x : Ω → ∀ i, L i), (∀ ω i, PDeep (p i) 0 (x ω i)) →
      (∀ B : Finset Ω, (∀ ω, ∃ ω' ∈ B, ∀ i, PDeep (p i) (k * u i) (x ω i - x ω' i)) →
        Real.exp (δ * k * ∑ i, (u i : ℝ) * Real.log (p i)) ≤ #B) →
      ∃ (J : Finset (Fin m)) (t : ∀ i, L i) (s : Fin m → ℕ),
        τ * ∑ i, (u i : ℝ) * Real.log (p i) ≤ ∑ i ∈ J, (u i : ℝ) * Real.log (p i) ∧
        (∀ i ∈ J, PDeep (p i) (s i) (t i) ∧ ¬ PDeep (p i) (s i + 1) (t i) ∧
          s i + Lw * u i ≤ C₁ * u i) ∧
        ∀ z : ℤ, ∃ a ∈ sumProd (Set.range x) C₂ C₃,
          ∃ a' ∈ sumProd (Set.range x) C₂ C₃,
            ∀ i ∈ J, PDeep (p i) (s i + Lw * u i) ((z : L i) * t i - (a i - a' i))

theorem exists_sp' {G : Type} {R : Type*} [CommRing R] {n₂ n₃ : ℕ} {x : G → R} {u : R}
    (h : u ∈ sumProd (Set.range x) n₂ n₃) :
    ∃ a : Fin n₃ → Fin n₂ → G, u = SEx.sp 1 x a := by
  obtain ⟨a, ha, rfl⟩ := h
  choose g hg using ha
  exact ⟨g, by simp [SEx.sp_comm, hg]⟩

theorem ev_pi {ι G : Type} {L : ι → Type} [∀ i, CommRing (L i)] {n₂ n₃ : ℕ}
    (E : SEx G n₂ n₃) (x : G → ∀ i, L i) (i : ι) :
    E.ev 1 (fun g => x g i) = SEx.sp 1 x E.u i - SEx.sp 1 x E.w i := by
  simp [SEx.ev, SEx.sp_comm, Finset.sum_apply, Finset.prod_apply]

theorem exists_sex' {ι G : Type} {L : ι → Type} [∀ i, CommRing (L i)] {n₂ n₃ : ℕ}
    {x : G → ∀ i, L i} {P : ℤ → ∀ i, L i → Prop} {t : ∀ i, L i}
    (h : ∀ z : ℤ, ∃ a ∈ sumProd (Set.range x) n₂ n₃, ∃ a' ∈ sumProd (Set.range x) n₂ n₃,
      ∀ i, P z i ((z : L i) * t i - (a i - a' i))) :
    ∃ E : ℤ → SEx G n₂ n₃, ∀ z i, P z i ((z : L i) * t i - (E z).ev 1 fun g => x g i) := by
  refine Classical.axiomOfChoice (r := fun z (E : SEx G n₂ n₃) =>
    ∀ i, P z i ((z : L i) * t i - E.ev 1 fun g => x g i)) fun z => ?_
  obtain ⟨a, ha, a', ha', h⟩ := h z
  obtain ⟨u, rfl⟩ := exists_sp' ha
  obtain ⟨w, rfl⟩ := exists_sp' ha'
  exact ⟨⟨u, w⟩, fun i => by rw [ev_pi]; exact h i⟩

open Cfg

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} {X : Cfg M}

theorem nonempty_prog {A : Finset (gen Ω)} {ξ : Sc X} {n₂ n₃ ng nb : ℕ} {C : Finset X.I}
    (E : ℤ → SEx (gen Ω) n₂ n₃) (hE : ∀ z, (E z).All (· ∈ A))
    (h : ∀ i ∈ C, ∃ τ σ β, OneOut (cp i) (ξ i) E (dp ng i) (dp nb i) τ σ β) :
    Nonempty (Prog A ξ n₂ n₃ ng nb C) := by
  obtain ⟨τ, hτ⟩ := choose_if (α := Vc) h
  obtain ⟨σ, hσ⟩ := choose_if (α := fun _ => ℤ) hτ
  obtain ⟨β, hβ⟩ := choose_if (α := fun _ => ℤ) hσ
  exact ⟨⟨τ, σ, β, E, hE, fun i hi => (hβ i hi).1, fun i hi => (hβ i hi).2.1,
    fun i hi => (hβ i hi).2.2.1, fun i hi => (hβ i hi).2.2.2.1, fun i hi => (hβ i hi).2.2.2.2.1,
    fun i hi => (hβ i hi).2.2.2.2.2.1, fun z i hi => (hβ i hi).2.2.2.2.2.2 z⟩⟩

theorem sum_scaled {ι : Type} (S : Finset ι) (m : ℕ) (t q : ι → ℕ) :
    ∑ i ∈ S, ((m * t i : ℕ) : ℝ) * Real.log (q i) = m * ∑ i ∈ S, (t i : ℝ) * Real.log (q i) := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem gap_arith {s c ng m t : ℕ} (ht : c ≤ t) (hm : 1 ≤ m) :
    (s + 3 * c + (ng * t : ℕ) : ℤ) ≤ (s + (ng + 5) * (m * t) : ℕ) := by
  have h1 : (ng + 5) * t ≤ (ng + 5) * (m * t) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm)
  have h2 : s + 3 * c + ng * t ≤ s + (ng + 5) * (m * t) := by
    rw [add_mul] at h1; omega
  exact_mod_cast h2

theorem exists_prog_card {D ng m k C₁ C₂ C₃ : ℕ} {δ τ W₀ : ℝ}
    (H : CardAt D (ng + 5) δ τ W₀ k C₁ C₂ C₃) (hD : r₀ M.𝔤 ≤ D) (hm : 1 ≤ m) (hk : 2 ≤ k * m) (hC₂ : 0 < C₂)
    {C : Finset X.I} {A : Finset (gen Ω)} {ξ : Sc X} (hC : Thin C) (hW : W₀ ≤ m * wt C)
    (hξ : ∀ i ∈ C, ∀ g ∈ A, (cp i).Loc (ξ i g) ∧ Dp X.c (ξ i g))
    (hM : Many C A ξ (k * m - 2) (δ * k * m * wt C)) :
    ∃ C' ⊆ C, τ * wt C ≤ wt C' ∧ Nonempty (Prog A ξ C₂ C₃ ng (C₁ * m) C') := by
  let ix : Fin #C ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let κ : ∀ j : Fin #C, Comp (pr (ix j).1) M.𝔤 := fun j => cp (ix j).1
  have hsum : ∑ j : Fin #C, ((m * t (ix j).1 : ℕ) : ℝ) * Real.log (pr (ix j).1) = m * wt C := by
    rw [sum_scaled, wt, ← sum_coe_sort C, ← ix.sum_comp]
    rfl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let x : A → ∀ j : Fin #C, LF (κ j) := fun g j => unemb (κ j) (ξ (ix j).1 g)
  have ex : ∀ (g : A) j, emb (κ j) (x g j) = ξ (ix j).1 g := fun g j =>
    emb_unemb _ (hξ _ (ix j).2 g g.2).1
  obtain ⟨J, t₀, s, hJ, hs, hz⟩ := H #C (fun j => pr (ix j).1) (fun j => LF (κ j))
    (fun j => m * t (ix j).1)
    (fun j j' e => ix.injective (Subtype.ext (hC _ (ix j).2 _ (ix j').2 e)))
    (fun j => ((lf_finrank (κ j)).trans (single_le_sum (f := fun i => finrank ℚ (M.𝔤.K i))
      (fun _ _ => Nat.zero_le _) (mem_univ _))).trans hD)
    (fun j => Nat.mul_pos hm (by have := t_ge (ix j).1; omega)) (hsum ▸ hW) A x
    (fun g j => pdeep_of_dp (gd (ix j).1) (by
      rw [ex]; simpa using (hξ _ (ix j).2 g g.2).2))
    (fun B hB => by
      rw [hsum, ← card_map (Function.Embedding.subtype _), ← mul_assoc]
      refine hM _ (fun g hg => ?_) fun g hg => ?_
      · obtain ⟨g', -, rfl⟩ := mem_map.1 hg
        exact g'.2
      · obtain ⟨g', hg', h⟩ := hB ⟨g, hg⟩
        refine ⟨g', mem_map_of_mem _ hg', fun i hi => ?_⟩
        obtain ⟨j, hj⟩ := ix.surjective ⟨i, hi⟩
        obtain rfl : (ix j).1 = i := congrArg Subtype.val hj
        have h1 := dp_of_pdeep (gd (ix j).1) (h j)
        rw [map_sub, ex, ex] at h1
        have h2 : dp (k * m - 2) (ix j).1 + dp 2 (ix j).1 = dp (k * m) (ix j).1 := by
          rw [← dp_add, Nat.sub_add_cancel hk]
        have h3 := t_ge (ix j).1
        rw [dp_def 2] at h2
        rw [← mul_assoc] at h1
        have h1' : Dp (dp (k * m) (ix j).1 - 2 * X.c) (ξ (ix j).1 g - ξ (ix j).1 g') := h1
        push_cast at h2
        exact h1'.mono (by omega))
  obtain ⟨E, hE⟩ := exists_sex' (x := x) (t := t₀) (P := fun _ j y => j ∈ J → PDeep (pr (ix j).1)
      (s j + (ng + 5) * (m * t (ix j).1)) y) hz
  let E' : ℤ → SEx (gen Ω) C₂ C₃ := fun z =>
    ⟨fun l l' => (E z).u l l', fun l l' => (E z).w l l'⟩
  let f : Fin #C ↪ X.I := ix.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨J.map f, fun i hi => ?_, ?_, nonempty_prog E'
    (fun z l l' => ⟨((E z).u l l').2, ((E z).w l l').2⟩) fun i hi => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact (ix j).2
  · rw [hsum, sum_scaled] at hJ
    rw [show wt (J.map f) = ∑ j ∈ J, u (f j) from sum_map _ _ _]
    refine le_of_mul_le_mul_left ?_ hm'
    rw [mul_left_comm]
    exact hJ
  · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    obtain ⟨-, h2, h3⟩ := hs j hj
    have h4 := t_ge (ix j).1
    have key : ∀ g : A, Dp 0 (ξ (ix j).1 g) ∧ (κ j).Loc (ξ (ix j).1 g) := fun g =>
      ⟨(hξ _ (ix j).2 g g.2).2.mono (by omega), (hξ _ (ix j).2 g g.2).1⟩
    have hb : ((s j + (ng + 5) * (m * t (ix j).1) : ℕ) : ℤ) ≤ dp (C₁ * m) (ix j).1 := by
      rw [dp, mul_assoc]
      exact_mod_cast h3
    exact exists_oneOut (κ := κ j) (gd (ix j).1) hC₂ (ξ := ξ (ix j).1) (E := E')
      (fun z l l' => ⟨key _, key _⟩) h2 (gap_arith (s := s j) (c := X.c) (ng := ng) (Nat.le_of_add_right_le h4) hm) (dp_nonneg _ _) hb
      fun z => hE z j hj

/-- Scalars from sum-product over local fields. Classes are counted at least `sl` units deep,
with rate `δ₀` per unit. -/
theorem nonempty_scalGen_card (H : SumProdCardC) (M : Model q₀ d Ω) {ng : ℕ} (_hng : 1 ≤ ng)
    (sl : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ S : ScalGen M ng, sl ≤ S.k ∧ S.δ ≤ δ₀ * (S.k + sl + 1) := by
  obtain ⟨τ, W₀, hτ, k, C₁, C₂, C₃, hk, hC₂, H⟩ := H (r₀ M.𝔤) (δ₀ / 3) (ng + 5) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = sl + 3 := ⟨_, rfl⟩
  have hkm : m ≤ k * m := Nat.le_mul_of_pos_left _ hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨⟨fun _ => C₂, fun _ => C₃, k * m - 2, δ₀ / 3 * k * m, τ, C₁ * m, max W₀ 0, hτ,
    by positivity, fun {X} f C A ξ hC _ hL hξ hM => ?_⟩, by dsimp only; omega, ?_⟩
  · exact exists_prog_card H le_rfl (by omega) (by omega) hC₂ hC
      (((le_max_left _ _).trans hL).trans (le_mul_of_one_le_left (wt_nonneg C) hm')) hξ hM
  · dsimp only
    have : ((k : ℝ) * m) ≤ 3 * ((k * m - 2 : ℕ) + sl + 1) := by
      exact_mod_cast (show k * m ≤ 3 * (k * m - 2 + sl + 1) by omega)
    nlinarith


end

end SumProduct
