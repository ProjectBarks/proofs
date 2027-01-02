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

public import SuperApproximation.Bounded.Cosets

/-!
# Decomposition of reductions modulo square-free numbers

The reduction of the center of `E` modulo `p` splits into primitive idempotents, and the
reduction of the model modulo a product of large primes is the product of the reductions
at the places above them.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Primitive idempotents -/

section Idem
variable {R : Type*} [Ring R] (Z : Subring R)

/-- An idempotent of `Z`. -/
def Idem (e : R) : Prop := e ∈ Z ∧ e * e = e

/-- A primitive idempotent of `Z`. -/
def Prim (e : R) : Prop := Idem Z e ∧ e ≠ 0 ∧ ∀ f, Idem Z f → f * e = 0 ∨ f * e = e

variable {Z} (hc : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
include hc

theorem Idem.mul {e f : R} (he : Idem Z e) (hf : Idem Z f) : Idem Z (f * e) :=
  ⟨Z.mul_mem hf.1 he.1, by
    rw [mul_assoc, ← mul_assoc e, hc e he.1 f hf.1, mul_assoc, he.2, ← mul_assoc, hf.2]⟩

theorem Idem.sub {e a : R} (he : Idem Z e) (ha : Idem Z a) (hae : a * e = a) :
    Idem Z (e - a) := by
  have hea : e * a = a := (hc e he.1 a ha.1).trans hae
  exact ⟨Z.sub_mem he.1 ha.1, by rw [sub_mul, mul_sub, mul_sub, he.2, hea, hae, ha.2]; abel⟩

/-- Every idempotent of a finite commutative subring is a sum of primitive idempotents. -/
theorem exists_prim_sum [Finite R] {e : R} (he : Idem Z e) :
    ∃ S : Finset R, (∀ s ∈ S, Prim Z s ∧ s * e = s) ∧ ∑ s ∈ S, s = e := by
  classical
  induction h : {x | Idem Z x ∧ x * e = x}.ncard using Nat.strong_induction_on generalizing e with
  | _ k ih =>
  by_cases h0 : e = 0
  · exact ⟨∅, by simp, by simp [h0]⟩
  by_cases hp : ∀ f, Idem Z f → f * e = 0 ∨ f * e = e
  · exact ⟨{e}, by simpa using ⟨⟨he, h0, hp⟩, he.2⟩, by simp⟩
  push Not at hp
  obtain ⟨f, hf, hf0, hfe⟩ := hp
  have ha := he.mul hc hf
  have hae : f * e * e = f * e := by rw [mul_assoc, he.2]
  set a := f * e
  have hb := he.sub hc ha hae
  have hbe : (e - a) * e = e - a := by rw [sub_mul, he.2, hae]
  have key : ∀ b, Idem Z b → b * e = b → b ≠ e →
      ∃ S : Finset R, (∀ s ∈ S, Prim Z s ∧ s * b = s) ∧ ∑ s ∈ S, s = b := fun b hb hbe hne => by
    refine ih _ ?_ hb rfl
    rw [← h]
    refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, ?_⟩, fun hsub => hne ?_⟩
    · rw [← hx.2, mul_assoc, hbe]
    · rw [← hbe, hc b hb.1 e he.1]; exact (hsub ⟨he, he.2⟩).2
  obtain ⟨S, hS, hSa⟩ := key a ha hae hfe
  obtain ⟨T, hT, hTb⟩ := key (e - a) hb hbe fun h' => hf0 (sub_eq_self.1 h')
  have hdis : Disjoint S T := disjoint_left.2 fun s hs ht => (hS s hs).1.2.1 (by
    rw [← (hT s ht).2, ← (hS s hs).2, mul_assoc, mul_sub, hae, ha.2, sub_self, mul_zero])
  have below : ∀ b s, b * e = b → s * b = s → s * e = s := fun b s h1 h2 => by
    rw [← h2, mul_assoc, h1]
  refine ⟨S ∪ T, fun s hs => ?_, by rw [sum_union hdis, hSa, hTb]; abel⟩
  rcases mem_union.1 hs with hs | hs
  · exact ⟨(hS s hs).1, below a s hae (hS s hs).2⟩
  · exact ⟨(hT s hs).1, below _ s hbe (hT s hs).2⟩

end Idem

/-! ### Corners and products -/

section Corner
variable {Γ R : Type*} [Group Γ] [Ring R]

/-- The action on the corner cut out by an idempotent commuting with the image. -/
def corner (φ : Γ →* R) (e : R) (he : e * e = e) (hc : ∀ g, φ g * e = e * φ g) : Γ →* R where
  toFun g := (φ g - 1) * e + 1
  map_one' := by simp
  map_mul' g h := by
    have : (φ g - 1) * e * ((φ h - 1) * e) = (φ g - 1) * (φ h - 1) * e := by
      rw [← mul_assoc, mul_assoc (φ g - 1), show e * (φ h - 1) = (φ h - 1) * e by
        rw [mul_sub, sub_mul, hc, mul_one, one_mul], ← mul_assoc, mul_assoc _ e, he]
    rw [add_mul, mul_add, this, mul_one, one_mul, map_mul]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel

theorem corner_eq_one (φ : Γ →* R) (e : R) (he : e * e = e) (hc : ∀ g, φ g * e = e * φ g)
    (g : Γ) : corner φ e he hc g = 1 ↔ (φ g - 1) * e = 0 := add_eq_right

end Corner

/-- A family of finite quotients mapping jointly onto their product. -/
structure Decomp (Γ : Type) [Group Γ] where
  n : ℕ
  pr : Fin n → ℕ
  F : Fin n → FQuot Γ
  surj : Function.Surjective fun (g : Γ) (i : Fin n) => (F i).π g

namespace Decomp
variable {Γ : Type} [Group Γ] (Dc : Decomp Γ)

/-- The joint map. -/
def π : Γ →* ∀ i, (Dc.F i).G := MonoidHom.pi fun i => (Dc.F i).π

theorem π_apply (g : Γ) (i : Fin Dc.n) : Dc.π g i = (Dc.F i).π g := rfl

end Decomp

theorem exists_of_indep {Γ ι : Type*} [Group Γ] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] (φ : ∀ i, Γ →* G i) (hφ : ∀ i, Function.Surjective (φ i))
    (h : ∀ i g, ∃ x, φ i x = φ i g ∧ ∀ j, j ≠ i → φ j x = 1) (y : ∀ i, G i) (S : Finset ι) :
    ∃ g, (∀ i ∈ S, φ i g = y i) ∧ ∀ i, i ∉ S → φ i g = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i _ => map_one _⟩
  | insert i S hi ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    obtain ⟨z, hz⟩ := hφ i (y i)
    obtain ⟨x, hx, hx'⟩ := h i z
    refine ⟨g * x, fun j hj => ?_, fun j hj => ?_⟩
    · rw [map_mul]
      rcases mem_insert.1 hj with rfl | hj
      · rw [hg' j hi, hx, hz, one_mul]
      · rw [hg j hj, hx' j fun e => hi (e ▸ hj), mul_one]
    · rw [mem_insert, not_or] at hj
      rw [map_mul, hg' j hj.2, hx' j hj.1, mul_one]

/-! ### The center of `E` -/

section Center
variable (𝔤 : LieModel)

theorem sc_mul_ne {i j : Fin 𝔤.r} (h : i ≠ j) (a : 𝔤.K i) (b : 𝔤.K j) :
    𝔤.sc i a * 𝔤.sc j b = 0 := by
  rw [← mul_one a, 𝔤.sc_mul, ← one_mul b, 𝔤.sc_mul, mul_assoc, ← mul_assoc (𝔤.sc i 1),
    𝔤.sc_orth i j h]
  simp

/-- The center of `E`, parametrized by the product of the centroids. -/
def zmap : (∀ i, 𝔤.K i) →ₐ[ℚ] QMat 𝔤.D :=
  AlgHom.ofLinearMap (∑ i, 𝔤.sc i ∘ₗ LinearMap.proj i) (by simpa using 𝔤.sc_sum) fun a b => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.mul_apply]
    rw [sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => sc_mul_ne 𝔤 hj.symm _ _) (by simp), 𝔤.sc_mul]

theorem zmap_apply (a : ∀ i, 𝔤.K i) : zmap 𝔤 a = ∑ i, 𝔤.sc i (a i) := by
  change (∑ i, 𝔤.sc i ∘ₗ LinearMap.proj i : (∀ i, 𝔤.K i) →ₗ[ℚ] QMat 𝔤.D) a = _
  simp

theorem mem_Z_iff (x : QMat 𝔤.D) : x ∈ 𝔤.Z ↔ ∃ a, zmap 𝔤 a = x := by
  simp only [zmap_apply, LieModel.Z, Set.mem_ofPred_eq, eq_comm]

theorem comm_of_mem_Z {x y : QMat 𝔤.D} (hx : x ∈ 𝔤.E) (hy : y ∈ 𝔤.Z) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := hy
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => hx i (a i)

/-- Integer matrices. -/
abbrev ZMat (D : ℕ) : Type := Matrix (Fin D) (Fin D) ℤ

/-- Integer matrices over `ℚ`. -/
abbrev zq (D : ℕ) : ZMat D →+* QMat D := (Int.castRingHom ℚ).mapMatrix

/-- Integer matrices modulo `q`. -/
abbrev zr (q D : ℕ) : ZMat D →+* RMat q D := (Int.castRingHom (ZMod q)).mapMatrix

/-- Integer matrices over `ℤ[1/q₀]`. -/
abbrev zs (q₀ D : ℕ) : ZMat D →+* SMat q₀ D := (Int.castRingHom (sint q₀)).mapMatrix

theorem redM_zq {q D : ℕ} (x : ZMat D) : redM q (zq D x) = zr q D x := by
  ext i j; simp [redM, ratMod]

theorem sqm_zs {q₀ D : ℕ} (x : ZMat D) : sqm q₀ D (zs q₀ D x) = zq D x := by
  ext i j; simp

theorem smod_zs {q₀ q D : ℕ} (hq : q.Coprime q₀) (x : ZMat D) : smod hq (zs q₀ D x) = zr q D x := by
  ext i j; simp

theorem intM_zq {D : ℕ} (x : ZMat D) : IntM (zq D x) := fun i j => den_one_intCast _

theorem exists_zq {D : ℕ} {x : QMat D} (h : IntM x) : ∃ z, zq D z = x :=
  ⟨Matrix.of fun i j => (x i j).num, Matrix.ext fun i j => num_cast (h i j)⟩

/-- The integral elements of the center. -/
def zint : Subring (ZMat 𝔤.D) := (zmap 𝔤).range.toSubring.comap (zq 𝔤.D)

theorem mem_zint {x : ZMat 𝔤.D} : x ∈ zint 𝔤 ↔ zq 𝔤.D x ∈ 𝔤.Z := (mem_Z_iff 𝔤 _).symm

/-- The reduction of the integral center. -/
def zred (p : ℕ) : Subring (RMat p 𝔤.D) := (zint 𝔤).map (zr p 𝔤.D)

theorem mem_zred {p : ℕ} {x : RMat p 𝔤.D} :
    x ∈ zred 𝔤 p ↔ ∃ e ∈ 𝔤.Z, IntM e ∧ redM p e = x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (mem_zint 𝔤).1 hz, intM_zq z, redM_zq z⟩
  · rintro ⟨e, he, hi, rfl⟩
    obtain ⟨z, rfl⟩ := exists_zq hi
    exact ⟨z, (mem_zint 𝔤).2 he, (redM_zq z).symm⟩

theorem zred_comm {p : ℕ} : ∀ x ∈ zred 𝔤 p, ∀ y ∈ zred 𝔤 p, x * y = y * x := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_
  change zq _ _ = zq _ _
  rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

theorem isPlace_iff {p : ℕ} {e : QMat 𝔤.D} :
    𝔤.IsPlace p e ↔ e ∈ 𝔤.Z ∧ IntM e ∧ Prim (zred 𝔤 p) (redM p e) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ⟨(mem_zred 𝔤).2 ⟨e, h1, h2, rfl⟩, h3⟩, h4, fun f hf => ?_⟩
    obtain ⟨f, f1, f2, rfl⟩ := (mem_zred 𝔤).1 hf.1
    exact h5 f f1 f2 hf.2
  · rintro ⟨h1, h2, ⟨-, h3⟩, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun f f1 f2 f3 => h5 _ ⟨(mem_zred 𝔤).2 ⟨f, f1, f2, rfl⟩, f3⟩⟩

/-- The places above `p`, as reduced idempotents. -/
def places (p : ℕ) : Finset (RMat p 𝔤.D) :=
  @filter _ (Prim (zred 𝔤 p)) (fun _ => Classical.propDecidable _)
    (if h : p = 0 then ∅ else haveI : NeZero p := ⟨h⟩; univ)

theorem mem_places {p : ℕ} (hp : p ≠ 0) {x : RMat p 𝔤.D} : x ∈ places 𝔤 p ↔ Prim (zred 𝔤 p) x := by
  unfold places; rw [dite_eq_right hp]; simp

open Classical in
/-- A lift of a reduced idempotent. -/
def plift {p : ℕ} (x : RMat p 𝔤.D) : QMat 𝔤.D :=
  if h : ∃ e, 𝔤.IsPlace p e ∧ redM p e = x then h.choose else 0

theorem plift_spec {p : ℕ} {x : RMat p 𝔤.D} (hx : Prim (zred 𝔤 p) x) :
    𝔤.IsPlace p (plift 𝔤 x) ∧ redM p (plift 𝔤 x) = x := by
  have h : ∃ e, 𝔤.IsPlace p e ∧ redM p e = x := by
    obtain ⟨e, h1, h2, rfl⟩ := (mem_zred 𝔤).1 hx.1.1
    exact ⟨e, (isPlace_iff 𝔤).2 ⟨h1, h2, hx⟩, rfl⟩
  unfold plift; rw [dite_eq_left h]; exact h.choose_spec

/-- A matrix killed by all places above `p` vanishes. -/
theorem eq_zero_of_places {p : ℕ} (hp : p ≠ 0) {y : RMat p 𝔤.D}
    (h : ∀ x ∈ places 𝔤 p, y * x = 0) : y = 0 := by
  have : NeZero p := ⟨hp⟩
  obtain ⟨S, hS, hsum⟩ := exists_prim_sum (zred_comm 𝔤 (p := p)) (e := 1)
    ⟨one_mem _, one_mul _⟩
  rw [← mul_one y, ← hsum, mul_sum]
  exact sum_eq_zero fun s hs => h s ((mem_places 𝔤 hp).2 (hS s hs).1)

end Center

/-! ### Kernels at places -/

section Model
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

theorem mred_comm (hq : p.Coprime q₀) {x : RMat p M.𝔤.D} (hx : x ∈ zred M.𝔤 p) (g : gen Ω) :
    mred M hq g * x = x * mred M hq g := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← smod_zs hq, mred_apply, ← map_mul, ← map_mul]
  congr 1
  apply sqm_inj
  rw [map_mul, map_mul, sqm_zs, sqm_sA]
  exact comm_of_mem_Z M.𝔤 (M.A_mem g) ((mem_zint M.𝔤).1 hz)

open Classical in
/-- The kernel at a reduced idempotent, `⊤` if the data are invalid. -/
def plker (p : ℕ) (x : RMat p M.𝔤.D) : Subgroup (gen Ω) :=
  if h : p ∈ moduli q₀ ∧ Idem (zred M.𝔤 p) x then
    (corner (mred M h.1.2) x h.2.2 (mred_comm M h.1.2 h.2.1)).toHomUnits.ker
  else ⊤

theorem mem_plker (hp : p ∈ moduli q₀) {x : RMat p M.𝔤.D} (hx : Idem (zred M.𝔤 p) x)
    (g : gen Ω) : g ∈ plker M p x ↔ (mred M hp.2 g - 1) * x = 0 := by
  unfold plker
  rw [dite_eq_left ⟨hp, hx⟩, MonoidHom.mem_ker, Units.ext_iff]
  exact corner_eq_one _ _ _ _ g

instance plker_normal (p : ℕ) (x : RMat p M.𝔤.D) : (plker M p x).Normal := by
  unfold plker; split_ifs <;> infer_instance

instance plker_fin (p : ℕ) (x : RMat p M.𝔤.D) : (plker M p x).FiniteIndex := by
  unfold plker; split_ifs with h
  · have : NeZero p := ⟨h.1.1.ne'⟩; infer_instance
  · infer_instance

theorem mker_le_plker (hp : p ∈ moduli q₀) {x : RMat p M.𝔤.D} (hx : Idem (zred M.𝔤 p) x) :
    M.ker p ≤ plker M p x := fun g hg => by
  rw [mem_plker M hp hx, (mem_mker M hp g).1 hg]; simp

theorem mem_mker_of_plker (hp : p ∈ moduli q₀) {g : gen Ω}
    (h : ∀ x ∈ places M.𝔤 p, g ∈ plker M p x) : g ∈ M.ker p := by
  rw [mem_mker M hp, ← sub_eq_zero]
  exact eq_zero_of_places M.𝔤 hp.1.ne' fun x hx =>
    (mem_plker M hp ((mem_places M.𝔤 hp.1.ne').1 hx).1 g).1 (h x hx)

theorem mem_placeKer (hp : p ∈ moduli q₀) {e : QMat M.𝔤.D} (he : M.𝔤.IsPlace p e) (g : gen Ω) :
    g ∈ M.placeKer p e ↔ g ∈ plker M p (redM p e) :=
  (mem_plker M hp ((isPlace_iff M.𝔤).1 he).2.2.1 g).symm

/-- The reduction at a place. -/
def cquot (p : ℕ) (x : RMat p M.𝔤.D) : FQuot (gen Ω) := quotBy (plker M p x)

theorem cquot_eq_one (p : ℕ) (x : RMat p M.𝔤.D) (g : gen Ω) :
    (cquot M p x).π g = 1 ↔ g ∈ plker M p x := QuotientGroup.eq_one_iff g

theorem cquot_eq_iff (p : ℕ) (x : RMat p M.𝔤.D) (g h : gen Ω) :
    (cquot M p x).π g = (cquot M p x).π h ↔ g⁻¹ * h ∈ plker M p x := by
  rw [← cquot_eq_one, map_mul, map_inv, inv_mul_eq_one]

theorem cquot_presents (hp : p ∈ moduli q₀) {e : QMat M.𝔤.D} (he : M.𝔤.IsPlace p e) :
    Presents (M.placeKer p e) (cquot M p (redM p e)).π :=
  ⟨(cquot M p _).surj, fun g => (cquot_eq_one M p _ g).trans (mem_placeKer M hp he g).symm⟩

/-- Applying a statement about places to the reduction at a reduced idempotent. -/
theorem atPlaces_cquot {p₀ : ℕ} {P : ℕ → QMat M.𝔤.D → ∀ (G : Type) [Group G] [Fintype G],
    (gen Ω →* G) → Prop} (hP : M.AtPlaces p₀ P) (hp : p.Prime) (hq : ¬ p ∣ q₀) (h0 : p₀ < p)
    {x : RMat p M.𝔤.D} (hx : x ∈ places M.𝔤 p) :
    P p (plift M.𝔤 x) (cquot M p x).G (cquot M p x).π := by
  obtain ⟨h1, h2⟩ := plift_spec M.𝔤 ((mem_places M.𝔤 hp.ne_zero).1 hx)
  have := cquot_presents M (prime_mem_moduli hp hq) h1
  rw [h2] at this
  exact hP p hp hq h0 _ h1 _ _ this

/-- Independence of the places above the primes in `J`. -/
theorem exists_indep {p₀ : ℕ} (hSt : Strong M p₀) {J : Finset ℕ}
    (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p) (hpJ : p ∈ J) {x : RMat p M.𝔤.D}
    (hx : x ∈ places M.𝔤 p) (g : gen Ω) :
    ∃ u, u⁻¹ * g ∈ plker M p x ∧ ∀ r ∈ J, ∀ y ∈ places M.𝔤 r,
      (⟨r, y⟩ : Σ p : ℕ, RMat p M.𝔤.D) ≠ ⟨p, x⟩ → u ∈ plker M r y := by
  have hm : ∀ p ∈ J, p ∈ moduli q₀ := fun p hp => prime_mem_moduli (hJ p hp).1 (hJ p hp).2.1
  obtain ⟨hp, hq, h0⟩ := hJ p hpJ
  obtain ⟨he, hx'⟩ := plift_spec M.𝔤 ((mem_places M.𝔤 hp.ne_zero).1 hx)
  generalize plift M.𝔤 x = e at he hx'
  subst hx'
  obtain ⟨h, hh, hh'⟩ := hSt.indep p hp hq h0 e he g
  have hJ' : ∀ r ∈ J.erase p, r.Prime ∧ ¬ r ∣ q₀ := fun r hr =>
    ⟨(hJ r (mem_of_mem_erase hr)).1, (hJ r (mem_of_mem_erase hr)).2.1⟩
  have := mker_normal M (hm p hpJ)
  have hcrt : M.ker (∏ r ∈ J.erase p, r) ⊔ M.ker p = ⊤ := by
    refine hSt.crt _ (prod_primes_moduli hJ') p (hm p hpJ) (Nat.Coprime.prod_left fun r hr =>
      (Nat.coprime_primes (hJ' r hr).1 hp).2 (ne_of_mem_erase hr)) fun r hr => ?_
    rw [Nat.primeFactors_mul (prod_primes_moduli hJ').1.ne' hp.ne_zero, hp.primeFactors,
      Nat.primeFactors_prod fun r hr => (hJ' r hr).1, mem_union, mem_singleton] at hr
    rcases hr with hr | rfl
    exacts [(hJ r (mem_of_mem_erase hr)).2.2, h0]
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_of_sup_top hcrt h
  refine ⟨u, ?_, fun r hrJ y hy hne => ?_⟩
  · have h1 := ((isPlace_iff M.𝔤).1 he).2.2.1
    have := mul_mem (mker_le_plker M (hm p hpJ) h1 hv) ((mem_placeKer M (hm p hpJ) he _).1 hh)
    rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
  · have hy' := (mem_places M.𝔤 (hJ r hrJ).1.ne_zero).1 hy
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨f1, f2⟩ := plift_spec M.𝔤 hy'
      have := (mem_placeKer M (hm r hrJ) f1 _).1 (hh' _ f1 fun e => hne (by rw [f2] at e; rw [e]))
      rw [f2] at this
      exact (Subgroup.mul_mem_cancel_right _ (mker_le_plker M (hm r hrJ) hy'.1 hv)).1 this
    · exact mker_le_plker M (hm r hrJ) hy'.1
        ((mem_mker_prod M hJ' u).1 hu r (mem_erase.2 ⟨hrp, hrJ⟩))

/-- The decomposition of the reduction modulo a product of large primes. -/
theorem exists_decomp {p₀ : ℕ} (hSt : Strong M p₀) {J : Finset ℕ}
    (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p) :
    ∃ Dc : Decomp (gen Ω), (∀ i, Dc.pr i ∈ J) ∧
      (∀ i, ∃ x ∈ places M.𝔤 (Dc.pr i), Dc.F i = cquot M (Dc.pr i) x) ∧
      ∀ (I : Finset ℕ), I ⊆ J → ∀ g, g ∈ M.ker (∏ p ∈ I, p) ↔
        ∀ i, Dc.pr i ∈ I → (Dc.F i).π g = 1 := by
  classical
  let T : Finset (Σ p : ℕ, RMat p M.𝔤.D) := J.sigma fun p => places M.𝔤 p
  let σ := (Fintype.equivFin T).symm
  have hT : ∀ i, (σ i).1.1 ∈ J ∧ (σ i).1.2 ∈ places M.𝔤 (σ i).1.1 := fun i => mem_sigma.1 (σ i).2
  let F : Fin (Fintype.card T) → FQuot (gen Ω) := fun i => cquot M (σ i).1.1 (σ i).1.2
  have hm : ∀ p ∈ J, p ∈ moduli q₀ := fun p hp => prime_mem_moduli (hJ p hp).1 (hJ p hp).2.1
  have hid : ∀ i, Idem (zred M.𝔤 (σ i).1.1) (σ i).1.2 := fun i =>
    ((mem_places M.𝔤 (hJ _ (hT i).1).1.ne_zero).1 (hT i).2).1
  refine ⟨⟨Fintype.card T, fun i => (σ i).1.1, F, fun y => ?_⟩,
    fun i => (hT _).1, fun i => ⟨_, (hT _).2, rfl⟩, fun I hI g => ?_⟩
  · obtain ⟨g, hg, -⟩ := exists_of_indep (fun i => (F i).π) (fun i => (F i).surj)
      (fun i g => by
        obtain ⟨u, hu, hu'⟩ := exists_indep M hSt hJ (hT i).1 (hT i).2 g
        exact ⟨u, (cquot_eq_iff M _ _ _ _).2 hu, fun j hj => (cquot_eq_one M _ _ _).2
          (hu' _ (hT j).1 _ (hT j).2 fun e => hj (σ.injective (Subtype.ext e)))⟩) y univ
    exact ⟨g, funext fun i => hg i (mem_univ i)⟩
  · rw [mem_mker_prod M fun r hr => ⟨(hJ r (hI hr)).1, (hJ r (hI hr)).2.1⟩]
    constructor
    · intro h i hi
      exact (cquot_eq_one M _ _ g).2 (mker_le_plker M (hm _ (hI hi)) (hid i) (h _ hi))
    · intro h r hr
      refine mem_mker_of_plker M (hm r (hI hr)) fun x hx => ?_
      have : ∀ s : T, s.1.1 ∈ I → g ∈ plker M s.1.1 s.1.2 := fun s hs => by
        obtain ⟨i, rfl⟩ := σ.surjective s
        exact (cquot_eq_one M _ _ g).1 (h i hs)
      exact this ⟨⟨r, x⟩, mem_sigma.2 ⟨hI hr, hx⟩⟩ hr

end Model

end

end Expansion
