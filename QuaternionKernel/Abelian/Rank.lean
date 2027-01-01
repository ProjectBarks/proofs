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

public import QuaternionKernel.Abelian.Val
public import QuaternionKernel.Abelian.Eig

/-!
# The linear algebra behind Lemma 24

The additive group `O` acts on a finite-dimensional subspace `Z` through `O / τ ^ (n+1) O`,
and some element of `τ ^ n O` acts nontrivially. Other operators twist the action by units.
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open Module Finset Val

variable {F V K : Type*} [Field F] [AddCommGroup V] [Module F V] [Field K]

/-- An action of the additive group `O / τ ^ N O` on the subspace `Z`. -/
structure Acts (v : Val K) (Z : Submodule F V) (T : K → End F V) (N : ℕ) : Prop where
  mem : ∀ x ∈ v.O, ∀ z ∈ Z, T x z ∈ Z
  add : ∀ x ∈ v.O, ∀ y ∈ v.O, ∀ z ∈ Z, T (x + y) z = T x (T y z)
  fix : ∀ x, v.D N x → ∀ z ∈ Z, T x z = z

/-- `S` maps `Z` onto itself and satisfies `S T x = T (c x) S` on `Z`. -/
structure Twists (v : Val K) (Z : Submodule F V) (T : K → End F V) (S : End F V) (c : K) :
    Prop where
  mem : ∀ z ∈ Z, S z ∈ Z
  surj : ∀ z ∈ Z, ∃ z' ∈ Z, S z' = z
  twist : ∀ x ∈ v.O, ∀ z ∈ Z, S (T x z) = T (c * x) (S z)

variable {v : Val K} {Z : Submodule F V} {T : K → End F V} {N : ℕ}

theorem Acts.congr (h : Acts v Z T N) {x y : K} (hy : y ∈ v.O) (hxy : v.D N (x - y)) {z : V}
    (hz : z ∈ Z) : T x z = T y z := by
  rw [← add_sub_cancel y x, h.add y hy _ hxy.mem z hz, h.fix _ hxy z hz]

/-- **Core of Lemma 24.** -/
theorem le_dispRank [FiniteDimensional F Z] {n : ℕ} (h : Acts v Z T (n + 1))
    (hpF : (v.p : F) ≠ 0) {t : K} (ht : v.D n t) {w : V} (hw : w ∈ Z) (hwt : T t w ≠ w)
    (hsq : ∀ u, v.U u → ∃ R : End F V, Twists v Z T R (u ^ 2))
    {S : End F V} {d : K} (hd : v.U d) (hd1 : ¬ v.D 1 (d - 1)) (hS : Twists v Z T S d) :
    2 ^ n ≤ dispRank Z S := by
  classical
  let L := AlgebraicClosure F
  have hpL : (v.p : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hpF
  obtain ⟨s, hs, hcov⟩ := exists_cover (v := v) (n + 1)
  have hT : ∀ x ∈ (v.O : Set K), ∀ z ∈ Z, T x z ∈ Z := h.mem
  have hit : ∀ i : ℕ, (i : K) * t ∈ v.O := fun i => (ht.mul_left (natCast_mem v.O i)).mem
  obtain ⟨φ, ζ, heig, ⟨z₀, hz₀, hφ⟩, hζt⟩ := exists_isEig (L := L) hT
    (fun x hx y hy z hz => by rw [← h.add x hx y hy z hz, ← h.add y hy x hx z hz, add_comm])
    s hs (fun x hx => by
      obtain ⟨r, hr, hxr⟩ := hcov x hx
      exact ⟨r, hr, fun z hz => h.congr (hs r hr) hxr hz⟩)
    ht.mem hpL (fun i => T (i * t)) (fun i => ⟨_, hit i, rfl⟩)
    (fun z hz => h.fix _ (by simpa using D.zero (v := v) (n + 1)) z hz)
    (fun z hz => h.fix _ (by
      rw [add_comm]; exact (D_one_iff.mpr v.p_mem).mul ht) z hz)
    (fun i z hz => by
      rw [← h.add t ht.mem _ (hit i) z hz]; congr 2; push_cast; ring) hw hwt
  -- `ζ` is nontrivial on every `c O` with `c ∉ τ ^ (n+1) O`
  have hprim : ∀ c ∈ v.O, ¬ v.D (n + 1) c → ∃ x ∈ v.O, ζ (c * x) ≠ 1 := fun c hc hc' => by
    obtain ⟨y, hy, rfl⟩ := exists_mul_eq hc hc' ht
    exact ⟨y, hy, hζt⟩
  -- distinct twists give distinct characters
  have hdist : ∀ c ∈ v.O, ∀ c' ∈ v.O, ¬ v.D (n + 1) (c - c') →
      ∃ x ∈ (v.O : Set K), ζ (c * x) ≠ ζ (c' * x) := fun c hc c' hc' hcc => by
    obtain ⟨x, hx, hζ⟩ := hprim _ (v.O.sub_mem hc hc') hcc
    refine ⟨x, hx, fun he => hζ ?_⟩
    have h1 := heig _ (v.O.mul_mem (v.O.sub_mem hc hc') hx) _ (h.mem _ (v.O.mul_mem hc' hx) _ hz₀)
    rw [← h.add _ (v.O.mul_mem (v.O.sub_mem hc hc') hx) _ (v.O.mul_mem hc' hx) _ hz₀,
      ← add_mul, sub_add_cancel, heig _ (v.O.mul_mem hc hx) _ hz₀,
      heig _ (v.O.mul_mem hc' hx) _ hz₀, he] at h1
    have h2 : ζ (c' * x) * φ z₀ ≠ 0 := by
      have h3 := heig _ (v.O.neg_mem (v.O.mul_mem hc' hx)) _ (h.mem _ (v.O.mul_mem hc' hx) _ hz₀)
      rw [← h.add _ (v.O.neg_mem (v.O.mul_mem hc' hx)) _ (v.O.mul_mem hc' hx) _ hz₀,
        neg_add_cancel, h.fix 0 (D.zero _) _ hz₀, heig _ (v.O.mul_mem hc' hx) _ hz₀] at h3
      rw [h3] at hφ; exact right_ne_zero_of_mul hφ
    exact (mul_eq_right₀ h2).mp h1.symm
  -- twisted functionals
  have htw : ∀ {R : End F V} {c : K}, c ∈ v.O → Twists v Z T R c →
      IsEig Z (v.O : Set K) T (φ ∘ₗ R) (fun x => ζ (c * x)) ∧ ∃ z ∈ Z, (φ ∘ₗ R) z ≠ 0 :=
    fun {R c} hc hR => ⟨fun x hx z hz => by
      change φ (R (T x z)) = ζ (c * x) * φ (R z)
      rw [hR.twist x hx z hz, heig _ (v.O.mul_mem hc hx) _ (hR.mem z hz)], by
      obtain ⟨z, hz, rfl⟩ := hR.surj z₀ hz₀
      exact ⟨z, hz, hφ⟩⟩
  choose R hR using fun i : Fin (2 ^ n) => hsq _ (U_pu (v := v) n i)
  let c : Fin (2 ^ n) → K := fun i => v.pu n i ^ 2
  have hc1 : ∀ i, v.D 1 (c i - 1) := fun i => by
    have := (D_pu (v := v) n i).mul_right (v.O.add_mem (U_pu (v := v) n i).1 v.O.one_mem)
    convert this using 1; simp only [c]; ring
  have hc : ∀ i, c i ∈ v.O := fun i => (U_pu n i).sq.1
  have hcd : ∀ i, c i * d ∈ v.O := fun i => v.O.mul_mem (hc i) hd.1
  have hcomp : ∀ i, Twists v Z T (R i * S) (c i * d) := fun i =>
    ⟨fun z hz => (hR i).mem _ (hS.mem z hz), fun z hz => by
      obtain ⟨z1, hz1, rfl⟩ := (hR i).surj z hz
      obtain ⟨z2, hz2, rfl⟩ := hS.surj z1 hz1
      exact ⟨z2, hz2, rfl⟩, fun x hx z hz => by
      change R i (S (T x z)) = T _ (R i (S z))
      rw [hS.twist x hx z hz, (hR i).twist _ (v.O.mul_mem hd.1 hx) _ (hS.mem z hz), mul_assoc]⟩
  let e : Fin (2 ^ n) ⊕ Fin (2 ^ n) → K := Sum.elim (fun i => c i * d) c
  let ψ : Fin (2 ^ n) ⊕ Fin (2 ^ n) → V →ₗ[F] L :=
    Sum.elim (fun i => φ ∘ₗ (R i * S)) fun i => φ ∘ₗ R i
  have he : ∀ k, e k ∈ v.O := by rintro (i | i); exacts [hcd i, hc i]
  have hψ : ∀ k, IsEig Z (v.O : Set K) T (ψ k) (fun x => ζ (e k * x)) ∧ ∃ z ∈ Z, ψ k z ≠ 0 := by
    rintro (i | i); exacts [htw (hcd i) (hcomp i), htw (hc i) (hR i)]
  have hsame : ∀ i j : Fin (2 ^ n), i ≠ j → ¬ v.D (n + 1) (c i - c j) := fun i j hij hh =>
    hij (Fin.ext (eq_of_D_pu i.2 j.2 hh))
  have hcross : ∀ i j, ¬ v.D (n + 1) (c i * d - c j) := fun i j hh => hd1 (by
    have h1 := ((hh.mono (Nat.le_add_left 1 n)).add (hc1 j)).sub ((hc1 i).mul_right hd.1)
    convert h1 using 1; ring)
  have hsep : ∀ k k', k ≠ k' → ¬ v.D (n + 1) (e k - e k') := by
    rintro (i | i) (j | j) hij hh
    · exact hsame i j (fun h => hij (h ▸ rfl)) (hd.D_mul (by
        convert hh using 1; simp only [e, Sum.elim_inl]; ring))
    · exact hcross i j hh
    · exact hcross j i (by convert hh.neg using 1; simp [e])
    · exact hsame i j (fun h => hij (h ▸ rfl)) hh
  refine le_finrank_map (S - 1) (fun i => φ ∘ₗ R i) fun a ha i => ?_
  refine eig_indep hT ψ (fun k x => ζ (e k * x)) univ (fun k _ => (hψ k).1)
    (fun k _ => (hψ k).2) (fun k _ k' _ hkk => hdist _ (he k) _ (he k') (hsep k k' hkk))
    (Sum.elim a fun i => -a i) (fun z hz => ?_) (Sum.inr i) (mem_univ _) |> neg_eq_zero.mp
  rw [Fintype.sum_sum_type, ← ha z hz, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change a i * φ (R i (S z)) + -a i * φ (R i z) = a i * φ (R i (S z - z))
  rw [map_sub, map_sub]; ring

end QuaternionKernel.Abelian
