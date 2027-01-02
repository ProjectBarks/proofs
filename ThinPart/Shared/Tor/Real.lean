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

public import ThinPart.Shared.Tor.Fit
public import ThinPart.GapTheory.AdjDensity
public import ThinPart.OrbitGeom.Cosets

@[expose] public section

set_option linter.all false

/-!
# Realization of coroot divisors

For each orbit of primes in the support of an admissible divisor we take a rational point of
the torus supported on that orbit. The elements of the lattice close to `1` elsewhere have an
open closure at a prime of the orbit, and conjugation by the torus point spreads this closure
over the root groups. Multiplying approximations of the local translations over all orbits
realizes the divisor.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus NumberField

noncomputable section

/-! ### Groups cut out by local conditions -/

section Grp
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- The elements of depth at least `n` at the primes of `T`. -/
def dpG (T : Pm L → Prop) (n : ℕ) : Subgroup (Mat D k)ˣ where
  carrier := {g | ∀ w, T w → up L g ∈ cgG w n}
  one_mem' w _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb w hw := by rw [map_mul]; exact mul_mem (ha w hw) (hb w hw)
  inv_mem' ha w hw := by rw [map_inv]; exact inv_mem (ha w hw)

theorem mem_dpG {T : Pm L → Prop} {n : ℕ} {g : (Mat D k)ˣ} :
    g ∈ dpG T n ↔ ∀ w, T w → up L g ∈ cgG w n := Iff.rfl

/-- Automorphisms normalizing `O` at the primes dividing `B` and integral at the other primes
outside `S`. -/
def kG (c : Bracket D k) (O : Submodule (𝓞 k) (Mat D k)) (B : ℕ) (S : Pm L → Prop) :
    Subgroup (Mat D k)ˣ where
  carrier := {g | g ∈ autGroup c ∧ (∀ p : ℕ, p.Prime → p ∣ B → g ∈ Nm O p) ∧
    ∀ w : Pm L, ¬ rc w ∣ B → ¬ S w → Ig w (up L g)}
  one_mem' := ⟨one_mem _, fun _ _ _ => one_mem _, fun _ _ _ => by rw [map_one]; exact ig_one⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun p hp hw => mul_mem (ha.2.1 p hp hw) (hb.2.1 p hp hw),
    fun w hw hs => by rw [map_mul]; exact (ha.2.2 w hw hs).mul (hb.2.2 w hw hs)⟩
  inv_mem' ha := ⟨inv_mem ha.1, fun p hp hw => inv_mem (ha.2.1 p hp hw),
    fun w hw hs => by rw [map_inv]; exact (ha.2.2 w hw hs).inv⟩

theorem conj_mem' {G : Type} [Group G] {H : Subgroup G} {s h : G} (hs : s ∈ H) (hh : h ∈ H) :
    s * h * s⁻¹ ∈ H := mul_mem (mul_mem hs hh) (inv_mem hs)

theorem cg_conj {w : Pm L} {i : ℤ} {s h : (Mat D L)ˣ} (hs : Ig w s) (hh : Cg w i h) :
    Cg w i (s * h * s⁻¹) := by
  have := dm_cju hs hh
  rwa [show cju s ((h : Mat D L) - 1) = cju s h - cju s 1 from map_sub (cjuHom s) _ _,
    cju_one] at this

theorem nm_of_norm {O : Submodule (𝓞 k) (Mat D k)} {p : ℕ} (hp : p.Prime) {g : (Mat D k)ˣ}
    (h : ∀ X, cju g X ∈ O ↔ X ∈ O) : g ∈ Nm O p :=
  nm_of_mem hp (fun X hX => lc_of_mem hp ((h X).2 hX)) fun X hX => lc_of_mem hp
    ((h _).1 (by rwa [cju_cju_inv]))

/-- A modulus of order at least `Q` at the primes dividing `B`. -/
theorem le_ord_pow {B : ℕ} (hB : 0 < B) (Q : ℕ) {w : Pm L} (h : rc w ∣ B) :
    (Q : ℤ) ≤ ord w ((B ^ Q : ℕ) : L) := by
  rw [Nat.cast_pow, ord_pow (Nat.cast_ne_zero.2 hB.ne')]
  have := ord_nat_pos hB.ne' h
  nlinarith

end Grp

/-! ### The fixed data -/

section Ctx
variable {D : ℕ} {k L Γ : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] [Group Γ] {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k}

/-- A group of automorphisms over `k` containing `Γ` and normalized by all automorphisms. -/
structure Nrm (c : Bracket D k) (ρ : Γ →* Mat D k) (J : Subgroup (Mat D k)ˣ) : Prop where
  le : J ≤ autGroup c
  mem : ∀ γ, ρ.toHomUnits γ ∈ J
  nrm : ∀ γ X, cju (ρ.toHomUnits γ) X ∈ repLat ρ ↔ X ∈ repLat ρ
  conj : ∀ s ∈ autGroup c, ∀ h ∈ J, s * h * s⁻¹ ∈ J
  inj : Function.Injective ρ
  inf : Infinite Γ

/-- The fixed data of the realization. -/
structure Ctx (G : GTor hc L g) (ρ : Γ →* Mat D k) where
  d : ℕ
  e : ℕ
  cmp : Cmp (repLat ρ) d e
  F : Finset (Mat D k)ˣ
  M : ℕ
  posM : 0 < M
  memF : ∀ f ∈ F, ∃ γ, ρ.toHomUnits γ = f
  span : ∀ w : Pm L, (Ideal.absNorm w.asIdeal).Prime →
      ∀ (i : ℤ) (Λ : AddSubgroup (Vec D k)) (x : Vec D k),
        (∀ y, Dv w (i + 1) (upv L y) → y ∈ Λ) →
        (∀ g ∈ F, (g : Mat D k) *ᵥ x ∈ Λ ∧ Dv w i (upv L ((g : Mat D k) *ᵥ x))) →
        ∀ A ∈ intMat k D, M • (A *ᵥ x) ∈ Λ
  B : ℕ
  posB : 0 < B
  dvd : e ∣ B
  good : ∀ w : Pm L, ¬ rc w ∣ B → GoodC w (c.map (algebraMap k L)) ∧ ord w (rc w : L) = 1 ∧
    Fb G.R w 0 ∧ dvOf G.z w = 0 ∧ ¬ rc w ∣ M ∧
    ∀ a : (Mat D k)ˣ, PreservesBracket c (a : Mat D k) →
      (∀ X, cju a X ∈ repLat ρ ↔ X ∈ repLat ρ) → Ig w (up L a)
  q : ℕ
  hq : ∀ w : Pm L, ord w (d : L) + ord w (e : L) + 1 ≤ q
  l : ℕ
  hl : ∀ (w : Pm L) (a : (Mat D k)ˣ), a ∈ autGroup c → a ∈ Nm (repLat ρ) (rc w) →
    Dk w (-l) (a : Mat D k)
  lf : ℕ
  hlf : ∀ w, Fb G.R w lf

variable (G : GTor hc L g) (ρ : Γ →* Mat D k)

theorem nonempty_ctx (hfg : (repLat ρ).FG) (hsp : Submodule.span k (Set.range ρ) = ⊤) :
    Nonempty (Ctx G ρ) := by
  have hsp' : Submodule.span k (repLat ρ : Set (Mat D k)) = ⊤ := by
    rw [repLat, Submodule.span_span_of_tower, hsp]
  obtain ⟨d, e, C⟩ := exists_cmp hfg hsp'
  obtain ⟨F, M, hM, hF, hs⟩ := exists_fam L ρ hfg hsp
  obtain ⟨n, hn, hden⟩ := exists_den_of_normalizes hc hfg hsp'
  obtain ⟨B, hB, hgood⟩ := (ev_goodC (c.map (algebraMap k L))).and (Ev.unram.and
    ((ev_fb G.R).and ((Ev.all fun j => Ev.unit (G.z j)).and ((Ev.not_dvd C.pos).and
    ((Ev.not_dvd C.pos').and ((Ev.not_dvd hM).and (Ev.not_dvd hn)))))))
  obtain ⟨q₁, h₁⟩ := exists_ord_le (L := L) C.pos
  obtain ⟨q₂, h₂⟩ := exists_ord_le (L := L) C.pos'
  obtain ⟨l, hl⟩ := C.exists_bd_nm (L := L) hc
  obtain ⟨lf, hlf⟩ := exists_fb G.R
  refine ⟨⟨d, e, C, F, M, hM, hF, hs, B * e, Nat.mul_pos hB C.pos', dvd_mul_left e B,
    fun w hw => ?_, q₁ + q₂ + 1, fun w => ?_, l, hl, lf, hlf⟩⟩
  · obtain ⟨a1, a2, a3, a4, -, -, a7, a8⟩ := hgood w fun h => hw (h.mul_right e)
    have key : ∀ a : (Mat D k)ˣ, PreservesBracket c (a : Mat D k) →
        (∀ X ∈ repLat ρ, cju a X ∈ repLat ρ) → Dk w 0 (a : Mat D k) := fun a ha h => by
      have := dk_int (hden a ha h) w
      rwa [dk_smul_iff hn, ord_nat_eq_zero a8, sub_zero] at this
    exact ⟨a1, a2, a3, funext a4, a7, fun a ha h => ⟨key a ha fun X => (h X).2,
      key a⁻¹ (preserves_inv ha) fun X hX => (h _).1 (by rwa [cju_cju_inv])⟩⟩
  · have := h₁ w; have := h₂ w; push_cast; omega

namespace Ctx
variable {G ρ} (X : Ctx G ρ) {J : Subgroup (Mat D k)ˣ}

/-- The group of admissible automorphisms off `S`. -/
abbrev K (S : Pm L → Prop) : Subgroup (Mat D k)ˣ := kG c (repLat ρ) X.B S

theorem mem_K (hJ : Nrm c ρ J) (S : Pm L → Prop) (γ : Γ) : ρ.toHomUnits γ ∈ X.K S :=
  ⟨hJ.le (hJ.mem γ), fun _ hp _ => nm_of_norm hp (hJ.nrm γ),
    fun w hw _ => (X.good w hw).2.2.2.2.2 _ (hJ.le (hJ.mem γ)) (hJ.nrm γ)⟩

theorem mem_K_of_cg {S : Pm L → Prop} {a : (Mat D k)ˣ} (ha : a ∈ autGroup c)
    (h1 : ∀ w : Pm L, rc w ∣ X.B → Cg w X.q (up L a))
    (h2 : ∀ w : Pm L, ¬ rc w ∣ X.B → ¬ S w → Ig w (up L a)) : a ∈ X.K S :=
  ⟨ha, fun _ hp hw => X.cmp.nm (L := L) hp fun w' e =>
    (h1 w' (e ▸ hw)).mono (X.hq w'), h2⟩

include X in
/-- A nontrivial element of `Γ` close to `1` modulo `N`. -/
theorem exists_seed (hJ : Nrm c ρ J) {N : ℕ} (hN : 0 < N) :
    ∃ b : (Mat D k)ˣ, (∃ γ, ρ.toHomUnits γ = b) ∧ b ≠ 1 ∧
      ∀ w : Pm L, Cg w (ord w (N : L)) (up L b) := by
  have := hJ.inf
  obtain ⟨Y0, _, f, hf⟩ := exists_finite_code (k := k) (D := D) X.cmp.pos
    (Nat.mul_pos X.cmp.pos hN)
  obtain ⟨γ, δ, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun γ : Γ => f (ρ γ)
  obtain ⟨Z, hZ, eZ⟩ := hf _ _ (X.cmp.le _ (mem_repLat ρ γ)) (X.cmp.le _ (mem_repLat ρ δ)) e
  refine ⟨ρ.toHomUnits (δ⁻¹ * γ), ⟨_, rfl⟩, fun h => hne ?_, fun w => ?_⟩
  · have : δ⁻¹ * γ = 1 := hJ.inj (by rw [map_one]; exact congrArg Units.val h)
    exact (inv_mul_eq_one.1 this).symm
  · have e1 : ρ (δ⁻¹ * γ) - 1 = (N : k) • (((X.d : k) • ρ δ⁻¹) * Z) := by
      rw [map_mul, ← show ρ δ⁻¹ * ρ δ = 1 by rw [← map_mul, inv_mul_cancel, map_one], ← mul_sub,
        eZ, mul_smul_comm, smul_mul_assoc, smul_smul, Nat.cast_mul, mul_comm (X.d : k)]
    have h2 := dk_int ((intMat k D).mul_mem (X.cmp.le _ (mem_repLat ρ δ⁻¹)) hZ) w
    have h3 : Dk w (ord w (N : L)) (ρ (δ⁻¹ * γ) - 1) := by
      rw [e1, dk_smul_iff hN, sub_self]; exact h2
    rwa [Dk, map_sub_one] at h3


/-! ### Realizing one divisor -/

/-- The data attached to one divisor. -/
structure Loc (δ : Div L G.S.r) where
  inQ : ∀ w, G.S.InQ (δ w)
  supp : ∀ w, δ w ≠ 0 → ¬ rc w ∣ X.B ∧ Split k w ∧ (Ideal.absNorm w.asIdeal).Prime
  equi : ∀ σ w i, G.S.ev (δ (mv σ w)) (G.π σ i) = G.S.ev (δ w) i
  E : ℕ
  hE : ∀ w, Sz G.S E (δ w)
  N : ℕ
  posN : 0 < N
  hN : ∀ w : Pm L, rc w ∣ X.B ∨ δ w ≠ 0 →
    ((X.q + (2 * E + 1) + 1 + 2 * X.lf : ℕ) : ℤ) ≤ ord w (N : L)

theorem nonempty_loc {δ : Div L G.S.r} (h : OkDiv G (pms L X.posB) δ) : Nonempty (X.Loc δ) := by
  classical
  obtain ⟨hQ, hs, j, z, hj, hz, e⟩ := h
  set T := (finite_supp hj e).toFinset
  have hT : ∀ w, w ∈ T ↔ δ w ≠ 0 := fun w => Set.Finite.mem_toFinset _
  obtain ⟨E, hE⟩ := exists_sz G.S T δ
  have hB : 0 < X.B * ∏ w ∈ T, rc w := Nat.mul_pos X.posB (prod_pos fun w _ => (rc_prime w).pos)
  refine ⟨⟨hQ, fun w hw => ⟨mt (mem_pms X.posB).2 (hs w hw).1, (hs w hw).2⟩,
    ev_mv G hj hz e, E, fun w => ?_, (X.B * ∏ w ∈ T, rc w) ^ (X.q + (2 * E + 1) + 1 + 2 * X.lf),
    pow_pos hB _, fun w hw => le_ord_pow hB _ ?_⟩⟩
  · by_cases hw : δ w = 0
    · intro i; rw [hw, ev_zero']; omega
    · exact hE w ((hT w).2 hw)
  · rcases hw with hw | hw
    · exact hw.mul_right _
    · exact (dvd_prod_of_mem rc ((hT w).2 hw)).mul_left _

variable {X} {δ : Div L G.S.r}

namespace Loc
variable (Y : X.Loc δ)

include Y in
theorem ne_zero_mv (σ : L ≃ₐ[k] L) {w : Pm L} (h : δ w ≠ 0) : δ (mv σ w) ≠ 0 := fun e =>
  h (G.S.ev_inj (funext fun i => by
    rw [← Y.equi σ w i, e, ev_zero', ev_zero']))

include Y in
theorem ne_zero_orb {w w' : Pm L} (h : Orb k w w') (hw : δ w ≠ 0) : δ w' ≠ 0 :=
  let ⟨σ, e⟩ := h; e ▸ Y.ne_zero_mv σ hw

/-- The elements of `J` admissible off the support. -/
abbrev H (J : Subgroup (Mat D k)ˣ) : Subgroup (Mat D k)ˣ := X.K (fun w => δ w ≠ 0) ⊓ J

/-- Depth on a part of the support. -/
abbrev Dp' (T : Pm L → Prop) : Subgroup (Mat D k)ˣ := dpG (fun w => δ w ≠ 0 ∧ T w) (2 * Y.E + 1)

include Y in
theorem fb {w : Pm L} (hw : δ w ≠ 0) : Fb G.R w 0 := (X.good w (Y.supp w hw).1).2.2.1

/-- Realization on one orbit. -/
theorem exists_one (hJ : Nrm c ρ J) {w : Pm L} (hw : δ w ≠ 0) :
    ∃ a ∈ H (X := X) (δ := δ) J, Fit G.R w (δ w) (up L a) ∧ a ∈ Y.Dp' fun w' => ¬ Orb k w w' := by
  obtain ⟨hB, hsp, hpr⟩ := Y.supp w hw
  obtain ⟨g1, g2, g3, -, g7, g8⟩ := X.good w hB
  obtain ⟨b, ⟨γ, rfl⟩, hb1, hb⟩ := X.exists_seed hJ Y.posN
  have hH : ∀ γ, ρ.toHomUnits γ ∈ H (X := X) (δ := δ) J := fun γ => ⟨X.mem_K hJ _ γ, hJ.mem γ⟩
  -- the torus point
  obtain ⟨s, hs, hs1, hs2⟩ := exists_sunit G hsp Y.posN
  set t := dn G hs with htdef
  have ht : up L t = G.R.T s := dn_eq G hs
  have hta : t ∈ autGroup c := dn_mem G hs
  have hcg : ∀ w', ¬ Orb k w w' → (rc w' ∣ X.B ∨ δ w' ≠ 0) →
      Cg w' ((X.q + (2 * Y.E + 1) + 1 : ℕ) : ℤ) (up L t) := fun w' h1 h2 => by
    rw [ht]
    refine Cg.mono ((X.hlf w').cg fun j => (hs2 w' h1 j w' rfl).2) ?_
    have := Y.hN w' h2
    push_cast at this ⊢; omega
  have htK : t ∈ X.K fun w => δ w ≠ 0 := X.mem_K_of_cg hta
    (fun w' h => (hcg w' (fun o => (Y.supp w' (Y.ne_zero_orb o hw)).1 h) (.inl h)).mono
      (by push_cast; omega))
    fun w' h1 h2 => by
      rw [ht]
      refine (X.good w' h1).2.2.1.ig (G.S.ev_inj (funext fun i => ?_))
      rw [ev_dvOf, ev_zero']
      exact (hs2 w' (fun o => h2 (Y.ne_zero_orb o hw)) i w' rfl).1
  have htD : t ∈ Y.Dp' fun w' => ¬ Orb k w w' := fun w' h =>
    cgG_of_cg ((hcg w' h.2 (.inr h.1)).mono (by push_cast; omega)) (by omega)
  -- the groups
  let H₀ : Subgroup (Mat D k)ˣ := H (X := X) (δ := δ) J ⊓ Y.Dp' fun w' => ¬ Orb k w w'
  let H₁ : Subgroup (Mat D k)ˣ := H (X := X) (δ := δ) J ⊓ Y.Dp' fun _ => True
  have hconj : ∀ h ∈ H₀, t * h * t⁻¹ ∈ H₀ := fun h hh =>
    ⟨⟨conj_mem' htK hh.1.1, hJ.conj t hta h hh.1.2⟩, conj_mem' htD hh.2⟩
  have hconj' : ∀ h ∈ H₀, t⁻¹ * h * t ∈ H₀ := fun h hh => by
    have := hJ.conj t⁻¹ (inv_mem hta) h hh.1.2
    have h1 := conj_mem' (inv_mem htK) hh.1.1
    have h2 := conj_mem' (inv_mem htD) hh.2
    rw [inv_inv] at this h1 h2
    exact ⟨⟨h1, this⟩, h2⟩
  have hbD : ρ.toHomUnits γ ∈ Y.Dp' fun _ => True := fun w' h =>
    cgG_of_cg ((hb w').mono (by have := Y.hN w' (.inr h.1); push_cast at this ⊢; omega))
      (by omega)
  have O : Opn w c (H₀.map (up L)) (H₁.map (up L)) X.F X.M :=
    { good := g1, ss := hc, split := hsp, unram := g2, unit := ord_nat_eq_zero g7,
      pos := X.posM
      le := by rintro _ ⟨h, hh, rfl⟩; exact preserves_map _ hh.1.1.1
      aut := fun f hf => by
        obtain ⟨δ', rfl⟩ := X.memF f hf
        refine ⟨(hH δ').1.1, g8 _ (hH δ').1.1 (hJ.nrm δ'), ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        refine ⟨_, ⟨conj_mem' (hH δ') hh.1, fun w' hw' => ?_⟩, by simp only [map_mul, map_inv]⟩
        have hi := (X.good w' (Y.supp w' hw'.1).1).2.2.2.2.2 _ (hH δ').1.1 (hJ.nrm δ')
        rw [map_mul, map_mul, map_inv]
        exact cgG_of_cg (cg_conj hi (hh.2 w' ⟨hw'.1, trivial⟩).1) (by omega)
      span := X.span w hpr }
  obtain ⟨m, -, hm⟩ := O.exists_open (hH γ).1.1 hb1 ⟨_, ⟨hH γ, hbD⟩, rfl⟩
    ((hb w).mono (by have := Y.hN w (.inr hw); push_cast at this; omega))
  have hx := xe_mem_clo G.R G.ss hm (s := s)
    (by rintro _ ⟨h, hh, rfl⟩; exact ⟨_, hconj h hh, by rw [map_mul, map_mul, map_inv, ht]⟩)
    (by rintro _ ⟨h, hh, rfl⟩; exact ⟨_, hconj' h hh, by rw [map_mul, map_mul, map_inv, ht]⟩)
  obtain ⟨u, hu⟩ := exists_unif w
  have hclo := cw_mem G.R (K := clo w (H₀.map (up L)))
    (fun j => cor_mem G.R G.ss j (hx _ (hs1 _)) (hx _ (hs1 _))) u (Y.inQ w)
  obtain ⟨_, ⟨a, ha, rfl⟩, hfit⟩ := exists_fit_of_apx (mem_clo.1 hclo)
  rw [dvOf_cw, hu, one_smul] at hfit
  exact ⟨a, ha.1, hfit, ha.2⟩

include Y in
/-- Realization of the whole divisor. -/
theorem exists_all (hJ : Nrm c ρ J) :
    ∃ a ∈ H (X := X) (δ := δ) J, ∀ w, δ w ≠ 0 → Fit G.R w (δ w) (up L a) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pm L), ∀ w, δ w ≠ 0 → w ∈ T :=
    ⟨pms L Y.posN, fun w hw => (mem_pms Y.posN).2 (by_contra fun h => by
      have := Y.hN w (.inr hw); rw [ord_nat_eq_zero h] at this; push_cast at this; omega)⟩
  have key : ∀ R : Finset (Pm L), ∃ a ∈ H (X := X) (δ := δ) J,
      (∀ w, δ w ≠ 0 → rep k w ∈ R → Fit G.R w (δ w) (up L a)) ∧
      a ∈ Y.Dp' fun w => rep k w ∉ R := fun R => by
    induction R using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, one_mem _⟩
    | insert v R hv ih =>
      obtain ⟨a, ha, hfit, hdp⟩ := ih
      by_cases hex : ∃ w, δ w ≠ 0 ∧ rep k w = v
      · obtain ⟨w₀, hw₀, rfl⟩ := hex
        obtain ⟨b, hb, hbf, hbd⟩ := Y.exists_one hJ hw₀
        refine ⟨b * a, mul_mem hb ha, fun w hw hr => ?_, fun w hw => ?_⟩
        · rw [map_mul]
          by_cases ho : Orb k w₀ w
          · obtain ⟨σ, rfl⟩ := ho
            refine (Fit.mv G Y.equi σ hbf).mul_right (Y.fb hw) (Y.hE _) ?_
            have := (hdp _ ⟨hw, show rep k _ ∉ R by rwa [← rep_eq ⟨σ, rfl⟩]⟩).1
            push_cast at this; exact this
          · have hr' : rep k w ∈ R := (mem_insert.1 hr).resolve_left fun e =>
              ho ((orb_rep w₀).trans (e ▸ (orb_rep w).symm))
            exact (hfit w hw hr').mul_left (ig_of_cgG (hbd w ⟨hw, ho⟩))
        · rw [map_mul]
          exact mul_mem (hbd w ⟨hw.1, fun ho => hw.2 (mem_insert.2 (.inl (rep_eq ho).symm))⟩)
            (hdp w ⟨hw.1, fun h => hw.2 (mem_insert_of_mem h)⟩)
      · exact ⟨a, ha, fun w hw hr => hfit w hw ((mem_insert.1 hr).resolve_left fun e =>
          hex ⟨w, hw, e⟩), fun w hw => hdp w ⟨hw.1, fun h => hw.2 (mem_insert_of_mem h)⟩⟩
  obtain ⟨a, ha, hfit, -⟩ := key (T.image (rep k))
  exact ⟨a, ha, fun w hw => hfit w hw (mem_image_of_mem _ (hT w hw))⟩

end Loc

/-- An admissible element fits at every good prime. -/
theorem fit_of {a : (Mat D k)ˣ} (ha : a ∈ X.K fun w => δ w ≠ 0)
    (h : ∀ w, δ w ≠ 0 → Fit G.R w (δ w) (up L a)) {w : Pm L} (hw : ¬ rc w ∣ X.B) :
    Fit G.R w (δ w) (up L a) := by
  by_cases e : δ w = 0
  · rw [e]; exact fit_zero (ha.2.2 w hw (not_not.2 e))
  · exact h w e

theorem cju_mem (hg : g ∈ repLat ρ) {a : (Mat D k)ˣ} (ha : a ∈ X.K fun w => δ w ≠ 0)
    (h : ∀ w, δ w ≠ 0 → Fit G.R w (δ w) (up L a)) : cju a g ∈ repLat ρ := by
  refine mem_of_lc ?_ fun p hp => ?_
  · obtain ⟨n, hn, h'⟩ := exists_nat_smul_mem_intMat (cju a g)
    exact ⟨X.e * n, Nat.mul_pos X.cmp.pos' hn, by rw [Nat.cast_mul, mul_smul]; exact X.cmp.ge _ h'⟩
  by_cases hB : p ∣ X.B
  · exact (ha.2.1 p hp hB g).2 (lc_of_mem hp hg)
  · refine X.cmp.lc_of_dk (L := L) hp (fun he => hB (he.trans X.dvd)) fun w e => ?_
    subst e
    rw [Dk, cju_map, G.eq]
    exact (fit_of ha h hB).cju (X.good w hB).2.2.1 (X.good w hB).2.2.2.1

theorem dvOf_eq {δ' : Div L G.S.r} (Y : X.Loc δ) (Y' : X.Loc δ') {a a' u : (Mat D k)ˣ} (ha : a ∈ X.K fun w => δ w ≠ 0)
    (h : ∀ w, δ w ≠ 0 → Fit G.R w (δ w) (up L a)) (ha' : a' ∈ X.K fun w => δ' w ≠ 0)
    (h' : ∀ w, δ' w ≠ 0 → Fit G.R w (δ' w) (up L a')) (hu : u ∈ autGroup c)
    (hun : ∀ Y, cju u Y ∈ repLat ρ ↔ Y ∈ repLat ρ) {z : Fin G.S.r → Lˣ}
    (hz : up L (a⁻¹ * u * a') = G.R.T z) : dvOf z = δ' - δ := by
  funext w
  rw [Pi.sub_apply]
  by_cases hB : rc w ∣ X.B
  · have hp := rc_prime w
    have h0 : δ w = 0 ∧ δ' w = 0 := ⟨by_contra fun e => (Y.supp w e).1 hB, by_contra fun e => (Y'.supp w e).1 hB⟩
    · have hm : a⁻¹ * u * a' ∈ autGroup c ⊓ Nm (repLat ρ) (rc w) :=
        mul_mem (mul_mem (inv_mem ⟨ha.1, ha.2.1 _ hp hB⟩) ⟨hu, nm_of_norm hp hun⟩)
          ⟨ha'.1, ha'.2.1 _ hp hB⟩
      rw [h0.1, h0.2, sub_zero]
      refine (X.hlf w).eq_zero (i := -X.l) fun n => ⟨?_, ?_⟩
      · have := pow_mem hm n
        rw [← hz, ← map_pow]; exact X.hl w _ this.1 this.2
      · have := pow_mem (inv_mem hm) n
        rw [← hz, ← map_inv, ← map_pow]; exact X.hl w _ this.1 this.2
  · obtain ⟨-, -, F, -, -, hI⟩ := X.good w hB
    rw [map_mul, map_mul, map_inv] at hz
    exact (fit_of ha h hB).sub F (fit_of ha' h' hB) (hI u hu hun) hz

end Ctx
end Ctx

/-! ### The ambient group -/

/-- By Borel density every lattice is infinite. -/
theorem infinite_lat {A : Amb} (Λ : Lat A) : Infinite Λ.Γ := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have hc := A.adm.2.1
  have hsc : ∀ v, ∃ r : ℝ, r • (1 : Mat A.n ℝ) = ad A.c v := fun v => by
    have := GapTheory.density A Λ ⊥ (Subgroup.finiteIndex_bot_iff.2 hfin) v
    refine (Submodule.span_le (p := Submodule.span ℝ {(1 : Mat A.n ℝ)})).2 ?_ this |>
      Submodule.mem_span_singleton.1
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot.1 hx]; exact Submodule.mem_span_singleton_self _
  have h0 : ∀ x y, br A.c x y = 0 := fun x y => ad_injective hc (by
    obtain ⟨r, hr⟩ := hsc x
    obtain ⟨r', hr'⟩ := hsc y
    rw [ad_br hc, ad_zero, ← hr, ← hr', smul_mul_smul_comm, smul_mul_smul_comm, mul_comm r,
      sub_self])
  have h1 : ∀ x, ad A.c x = 0 := fun x =>
    toLin'.injective (LinearMap.ext fun y => by
      rw [toLin'_apply, toLin'_apply, ad_mulVec, h0, zero_mulVec])
  have : Nonempty (Fin A.n) := ⟨⟨0, A.adm.1⟩⟩
  exact not_subsingleton (Vec A.n ℝ) ⟨fun x y => sub_eq_zero.1
    (eq_zero_of_killing hc fun z => by rw [killing, h1, zero_mul, trace_zero])⟩

variable {A : Amb} (P : Arith A)

/-- The automorphisms over `k` realized in `G`. -/
def rlz : Subgroup (Mat P.D P.k)ˣ :=
  autGroup P.ck ⊓ (AdjointGroup A.c).comap (Units.map (P.pr.real : Mat P.D P.k →* Mat A.n ℝ))

theorem nrm_rlz (r : Rat P) : Nrm P.ck r.σ (rlz P) where
  le _ h := h.1
  mem γ := ⟨r.aut γ, by
    change Units.map _ (r.σ.toHomUnits γ) ∈ AdjointGroup A.c
    rw [show Units.map (P.pr.real : Mat P.D P.k →* Mat A.n ℝ) (r.σ.toHomUnits γ) =
      ((γ : A.G) : GL (Fin A.n) ℝ) from Units.ext (r.real_eq γ)]
    exact (γ : A.G).2⟩
  nrm γ := (OrbitGeom.isNormz_rat r γ).2
  conj s hs h hh := ⟨conj_mem' hs hh.1, by
    change Units.map _ (s * h * s⁻¹) ∈ AdjointGroup A.c
    rw [map_mul, map_mul, map_inv]
    exact OrbitGeom.conj_mem_adjointGroup (OrbitGeom.preserves_real P.pr hs) hh.2⟩
  inj := OrbitGeom.σ_injective r
  inf := infinite_lat P.toLat

/-- **Realization of coroot divisors.** -/
theorem realC (A : Amb) : RealC A := by
  intro P r γ L _ _ _ _ G _
  obtain ⟨X⟩ := nonempty_ctx G r.σ (fg_repLat r.integral r.span) r.span
  refine ⟨pms L X.posB, fun ι δ hδ => ?_⟩
  have key : ∀ i, ∃ a ∈ X.K (fun w => δ i w ≠ 0) ⊓ rlz P,
      ∀ w, δ i w ≠ 0 → Fit G.R w (δ i w) (up L a) := fun i =>
    (X.nonempty_loc (hδ i)).some.exists_all (nrm_rlz P r)
  choose a ha hfit using key
  exact ⟨a, fun i => ⟨_, (ha i).2.2⟩, fun i => ⟨(ha i).2.1, rfl⟩,
    fun i => Ctx.cju_mem (mem_repLat r.σ γ) (ha i).1 (hfit i),
    fun i i' d hd z hz => Ctx.dvOf_eq (X.nonempty_loc (hδ i)).some (X.nonempty_loc (hδ i')).some (ha i).1 (hfit i) (ha i').1 (hfit i') hd.1 hd.2 hz⟩

end

end Shared.Tor
