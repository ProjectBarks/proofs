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

public import QuaternionKernel.Abelian.Rank
public import QuaternionKernel.Abelian.Rep

/-!
# The window at one place: Lemmas 23 and 24

`Loc K H` records what is used about the local group `H = SL₂(K)`. The group `H` embeds in
an ambient group `G` acting on `V`, with a subgroup `Kc` (the compact open group) and a
subgroup `R ≤ Kc` (its part away from the place).
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open Module Finset Submodule Val

/-- The data used about a local group `H = SL₂(K)`. -/
structure Loc (K H : Type*) [Field K] [Group H] where
  val : Val K
  /-- The congruence subgroups. -/
  C : ℕ → Subgroup H
  anti : Antitone C
  conj : ∀ m, ∀ k ∈ C 0, ∀ g ∈ C m, k * g * k⁻¹ ∈ C m
  /-- Upper unipotent elements. -/
  un : K → H
  un_add : ∀ x y, un (x + y) = un x * un y
  un_mem : ∀ m x, val.D m x → un x ∈ C m
  /-- The unipotent elements normally generate `H`. -/
  gen : ∀ N : Subgroup H, N.Normal → (∀ x, un x ∈ N) → N = ⊤
  /-- Diagonal elements `diag(u, u⁻¹)`. -/
  dg : K → H
  dg_mem : ∀ u, val.U u → dg u ∈ C 0
  dg_un : ∀ u, val.U u → ∀ x, dg u * un x = un (u ^ 2 * x) * dg u
  /-- `b = diag(τ, τ⁻¹)`. -/
  b : H
  b_un : ∀ x, b * un x = un (val.τ ^ 2 * x) * b
  /-- Input for Lemma 23. -/
  inter : ∀ m e, 1 ≤ m → ∀ g ∈ C (m + 2 * e), (b ^ e)⁻¹ * g * b ^ e ∈ C m

variable {K H : Type*} [Field K] [Group H]

namespace Loc

variable (L : Loc K H)

/-- `g` is conjugate under `C 0` to `diag(u, u⁻¹)` with `u² ≢ 1 mod τ`. -/
def Shallow (g : H) : Prop :=
  ∃ k ∈ L.C 0, ∃ u, L.val.U u ∧ ¬ L.val.D 1 (u ^ 2 - 1) ∧ g = k * L.dg u * k⁻¹

theorem bpow_un (e : ℕ) (x : K) :
    L.b ^ e * L.un x = L.un (L.val.τ ^ (2 * e) * x) * L.b ^ e := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, mul_assoc, L.b_un, ← mul_assoc, ih, ← mul_assoc, mul_assoc (L.un _)]
    congr 3; ring

end Loc

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]

/-- How the local group sits inside the ambient group. -/
structure Amb (L : Loc K H) (ι : H →* G) (Kc R : Subgroup G) : Prop where
  le : R ≤ Kc
  lift : ∀ g ∈ L.C 0, ι g ∈ Kc
  split : ∀ k ∈ Kc, ∃ g ∈ L.C 0, ∃ r ∈ R, k = ι g * r
  comm : ∀ r ∈ R, ∀ g, Commute (ι g) r

variable (L : Loc K H) (ι : H →* G) (ρ : Representation F G V)

/-- A vector moved by some `un x` with `x ∈ O`. `C (m+1)` fixes it, `un (τ ^ (n+1) O)` fixes
it and `un t` with `t ∈ τ ^ n O` moves it. -/
structure Seed where
  y : V
  m : ℕ
  n : ℕ
  t : K
  fix : ∀ g ∈ L.C (m + 1), ρ (ι g) y = y
  fixN : ∀ x, L.val.D (n + 1) x → ρ (ι (L.un x)) y = y
  ht : L.val.D n t
  move : ρ (ι (L.un t)) y ≠ y

variable {L ι ρ}

theorem un_bpow (e : ℕ) (x : K) (y : V) :
    ρ (ι (L.un (L.val.τ ^ (2 * e) * x))) (ρ (ι (L.b ^ e)) y) =
      ρ (ι (L.b ^ e)) (ρ (ι (L.un x)) y) := by
  rw [← rep_mul, ← rep_mul, ← map_mul, ← map_mul, L.bpow_un]

/-- If the local group moves some vector, there is a seed. -/
theorem exists_seed (hsm : ∀ y : V, ∃ m : ℕ, ∀ g ∈ L.C (m + 1), ρ (ι g) y = y) {y : V} {g : H}
    (hg : ρ (ι g) y ≠ y) : Nonempty (Seed L ι ρ) := by
  classical
  let σ : Representation F H V := ρ.comp ι
  obtain ⟨x₀, hx₀, g', hg'⟩ : ∃ x ∈ L.val.O, ∃ g' : H, σ (L.un x) (σ g' y) ≠ σ g' y := by
    by_contra hno
    push Not at hno
    have : orbitKer σ y = ⊤ := by
      refine L.gen _ inferInstance fun x g => ?_
      obtain ⟨k, hk⟩ := L.val.denom x
      have hk' : L.val.τ ^ (2 * k) * x ∈ L.val.O := by
        rw [two_mul, pow_add, mul_assoc]; exact L.val.O.mul_mem (pow_mem k) hk
      apply rep_inj σ (L.b ^ k)
      have := hno _ hk' (L.b ^ k * g)
      rwa [rep_mul, show σ (L.un _) (σ (L.b ^ k) (σ g y)) = _ from un_bpow k x _] at this
    have h := (this ▸ Subgroup.mem_top g : g ∈ orbitKer σ y) 1
    simp at h
    exact hg h
  set z := σ g' y
  obtain ⟨m, hm⟩ := hsm z
  have hex : ∃ i, ∀ x, L.val.D i x → ρ (ι (L.un x)) z = z :=
    ⟨m + 1, fun x hx => hm _ (L.un_mem _ x hx)⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hg' ?_
    have := Nat.find_spec hex
    rw [h0] at this
    exact this x₀ (D_zero_iff.mpr hx₀)
  have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
  push Not at hmin
  obtain ⟨t, ht, htz⟩ := hmin
  exact ⟨⟨z, m, n, t, hm, hn ▸ Nat.find_spec hex, ht, htz⟩⟩

/-! ## Lemma 24 on a subspace -/

variable (L ι ρ) in
/-- The vectors of `Y` fixed by `un (τ ^ N O)`. -/
def fixU (Y : Submodule F V) (N : ℕ) : Submodule F V where
  carrier := {z | z ∈ Y ∧ ∀ x, L.val.D N x → ρ (ι (L.un x)) z = z}
  add_mem' ha hb := ⟨Y.add_mem ha.1 hb.1, fun x hx => by rw [map_add, ha.2 x hx, hb.2 x hx]⟩
  zero_mem' := ⟨Y.zero_mem, fun _ _ => map_zero _⟩
  smul_mem' c _ ha := ⟨Y.smul_mem c ha.1, fun x hx => by rw [map_smul, ha.2 x hx]⟩

theorem fixU_le (Y : Submodule F V) (N : ℕ) : fixU L ι ρ Y N ≤ Y := fun _ h => h.1

variable {Y : Submodule F V} {N : ℕ}

theorem acts_fixU (hY : ∀ g ∈ L.C 0, ∀ z ∈ Y, ρ (ι g) z ∈ Y) :
    Acts L.val (fixU L ι ρ Y N) (fun x => ρ (ι (L.un x))) N where
  mem x hx z hz := ⟨hY _ (L.un_mem 0 x (D_zero_iff.mpr hx)) z hz.1, fun y hy => by
    rw [← rep_mul, ← map_mul, ← L.un_add, add_comm, L.un_add, map_mul, rep_mul, hz.2 y hy]⟩
  add x _ y _ z _ := by rw [L.un_add, map_mul, rep_mul]
  fix x hx z hz := hz.2 x hx

/-- An element `g` normalizing the unipotent group by a unit `c` twists `fixU`. -/
theorem twists_fixU {g : G} (hg : ∀ z ∈ Y, ρ g z ∈ Y) (hg' : ∀ z ∈ Y, ρ g⁻¹ z ∈ Y) {c : K}
    (hc : L.val.U c) (htw : ∀ x, g * ι (L.un x) = ι (L.un (c * x)) * g) :
    Twists L.val (fixU L ι ρ Y N) (fun x => ρ (ι (L.un x))) (ρ g) c := by
  have h1 : ∀ x z, ρ g (ρ (ι (L.un x)) z) = ρ (ι (L.un (c * x))) (ρ g z) := fun x z => by
    rw [← rep_mul, ← rep_mul, htw]
  have h2 : ∀ x z, ρ (ι (L.un x)) (ρ g z) = ρ g (ρ (ι (L.un (c⁻¹ * x))) z) := fun x z => by
    rw [h1, mul_inv_cancel_left₀ hc.ne]
  have h3 : ∀ x z, ρ (ι (L.un x)) (ρ g⁻¹ z) = ρ g⁻¹ (ρ (ι (L.un (c * x))) z) := fun x z => by
    apply rep_inj ρ g
    rw [ρ.self_inv_apply, h1, ρ.self_inv_apply]
  refine ⟨fun z hz => ⟨hg z hz.1, fun x hx => ?_⟩, fun z hz => ⟨ρ g⁻¹ z, ⟨hg' z hz.1,
    fun x hx => ?_⟩, ρ.self_inv_apply g z⟩, fun x _ z _ => h1 x z⟩
  · rw [h2, hz.2 _ (hx.mul_left hc.inv_mem)]
  · rw [h3, hz.2 _ (hx.mul_left hc.1)]

theorem dg_tw (u : K) (hu : L.val.U u) (x : K) :
    ι (L.dg u) * ι (L.un x) = ι (L.un (u ^ 2 * x)) * ι (L.dg u) := by
  rw [← map_mul, ← map_mul, L.dg_un u hu]

/-- **Lemma 24 on any subspace.** -/
theorem le_dispRank_of_shallow [FiniteDimensional F Y] (hpF : (L.val.p : F) ≠ 0)
    (hY : ∀ g ∈ L.C 0, ∀ z ∈ Y, ρ (ι g) z ∈ Y) {n : ℕ} {t : K} (ht : L.val.D n t) {w : V}
    (hw : w ∈ fixU L ι ρ Y (n + 1)) (hwt : ρ (ι (L.un t)) w ≠ w) {g : H} (hg : L.Shallow g)
    {r : G} (hr : ∀ z ∈ Y, ρ r z ∈ Y) (hr' : ∀ z ∈ Y, ρ r⁻¹ z ∈ Y)
    (hrc : ∀ h, Commute (ι h) r) : 2 ^ n ≤ dispRank Y (ρ (ι g * r)) := by
  obtain ⟨k, hk, u, hu, hu1, rfl⟩ := hg
  have hY' : ∀ g ∈ L.C 0, ∀ z ∈ Y, ρ (ι g)⁻¹ z ∈ Y := fun g hg => by
    rw [← map_inv]; exact hY _ ((L.C 0).inv_mem hg)
  have : FiniteDimensional F (fixU L ι ρ Y (n + 1)) :=
    Submodule.finiteDimensional_of_le (fixU_le Y _)
  have hmain := le_dispRank (acts_fixU hY) hpF ht hw hwt
    (fun u hu => ⟨_, twists_fixU (hY _ (L.dg_mem u hu)) (hY' _ (L.dg_mem u hu)) hu.sq
      (dg_tw u hu)⟩) hu.sq hu1
    (twists_fixU (g := ι (L.dg u) * r) (fun z hz => by
        rw [rep_mul]; exact hY _ (L.dg_mem u hu) _ (hr z hz))
      (fun z hz => by rw [mul_inv_rev, rep_mul]; exact hr' _ (hY' _ (L.dg_mem u hu) _ hz))
      hu.sq fun x => by rw [mul_assoc, ← (hrc _).eq, ← mul_assoc, dg_tw u hu, mul_assoc])
  have he : ρ (ι (k * L.dg u * k⁻¹) * r) = ρ (ι k) * ρ (ι (L.dg u) * r) * ρ (ι k)⁻¹ := by
    rw [← map_mul ρ, ← map_mul ρ, ← map_inv ι, map_mul ι, map_mul ι, mul_assoc _ _ r,
      (hrc _).eq]
    simp only [mul_assoc]
  rw [he]
  exact hmain.trans ((Submodule.finrank_mono (Submodule.map_mono (fixU_le Y _))).trans
    (dispRank_le_conj (hY k hk) _))

/-! ## The window -/

variable (L ι ρ) in
/-- The window `Y(e)`. -/
abbrev window (Kc : Subgroup G) (y : V) (e : ℕ) : Submodule F V :=
  orbitSpan ρ Kc (ρ (ι (L.b ^ e)) y)

variable {Kc R : Subgroup G}

/-- **Lemma 23.** `C (m+1+2e)` and every `R`-normalized subgroup `U ≤ R` fixing `y` fix the
window. -/
theorem Amb.fixes (P : Amb L ι Kc R) (s : Seed L ι ρ) {e : ℕ} {U : Subgroup G} (hU : U ≤ R)
    (hN : ∀ r ∈ R, ∀ u ∈ U, r⁻¹ * u * r ∈ U) (hy : ∀ u ∈ U, ρ u s.y = s.y) {g : H}
    (hg : g ∈ L.C (s.m + 1 + 2 * e)) {u : G} (hu : u ∈ U) {x : V}
    (hx : x ∈ window L ι ρ Kc s.y e) : ρ (ι g * u) x = x := by
  refine fixed_of_mem_orbitSpan (fun k hk => ?_) hx
  obtain ⟨h, hh, r, hr, rfl⟩ := P.split k hk
  have hc : h⁻¹ * g * h ∈ L.C (s.m + 1 + 2 * e) := by
    simpa using L.conj _ _ ((L.C 0).inv_mem hh) g hg
  have h1 := s.fix _ (L.inter _ e (Nat.succ_pos _) _ hc)
  have h2 := hN r hr u hu
  have hcm : ∀ r ∈ R, ∀ (g : H) (z : V), ρ r (ρ (ι g) z) = ρ (ι g) (ρ r z) := fun r hr g z => by
    rw [← rep_mul, ← rep_mul, (P.comm r hr g).eq]
  have e1 : ι g * ι h = ι h * ι (h⁻¹ * g * h) := by
    rw [← map_mul, ← map_mul]; congr 1; group
  have e2 : ι (h⁻¹ * g * h) * ι (L.b ^ e) =
      ι (L.b ^ e) * ι ((L.b ^ e)⁻¹ * (h⁻¹ * g * h) * L.b ^ e) := by
    rw [← map_mul, ← map_mul]; congr 1; simp only [mul_assoc, mul_inv_cancel_left]
  have e3 : u * r = r * (r⁻¹ * u * r) := by group
  simp only [rep_mul]
  rw [hcm u (hU hu), ← rep_mul ρ u, e3, rep_mul, hcm _ (hU h2), hy _ h2, ← rep_mul ρ (ι g), e1,
    rep_mul, ← hcm r hr, ← rep_mul ρ (ι (h⁻¹ * g * h)), e2, rep_mul, h1]

/-- **Lemma 24.** -/
theorem Amb.le_dispRank (P : Amb L ι Kc R) (hpF : (L.val.p : F) ≠ 0) (s : Seed L ι ρ) (e : ℕ)
    [FiniteDimensional F (window L ι ρ Kc s.y e)] {r : G} {g : H} (hr : r ∈ R)
    (hg : L.Shallow g) : 2 ^ (s.n + 2 * e) ≤ dispRank (window L ι ρ Kc s.y e) (ρ (ι g * r)) := by
  refine le_dispRank_of_shallow (t := L.val.τ ^ (2 * e) * s.t) hpF
    (fun g hg z hz => orbitSpan_stable (P.lift g hg) hz) ?_ ⟨self_mem_orbitSpan, fun x hx => ?_⟩
    ?_ hg (fun z hz => orbitSpan_stable (P.le hr) hz)
    (fun z hz => orbitSpan_stable (P.le (R.inv_mem hr)) hz) (P.comm r hr)
  · rw [add_comm]; exact D_pow_mul.mpr s.ht
  · obtain ⟨x', hx', rfl⟩ := D_iff.mp hx
    rw [show L.val.τ ^ (s.n + 2 * e + 1) * x' = L.val.τ ^ (2 * e) * (L.val.τ ^ (s.n + 1) * x') by
      ring, un_bpow, s.fixN _ (D_iff.mpr ⟨x', hx', rfl⟩)]
  · rw [un_bpow]; exact fun h => s.move (rep_inj ρ _ h)

end QuaternionKernel.Abelian
