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
public import DegreeSixKernel.CubicSupply.Ob.Cnt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Assembly of Orbits -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {I : Invol Z} {V : Finset Place} {k : ℕ} {B : Finset Place}

theorem ev_eq_cv {R : Type} [CommRing R] (f : Cub) (z : R) : ev f z = cv f z := by
  simp only [ev, cv, cub]; push_cast; ring

theorem mem_of_dvd_modV {p : ℕ} (hp : p.Prime) (h : p ∣ modV V) : placeOf p hp ∈ V :=
  dvd_modV.1 (by rwa [prime_placeOf])

/-- The data of the request. -/
def spec (X : Fix I B k) (E : Eich I X.V k) : Spec where
  m := modV X.V
  c := X.c
  K := X.K
  f₀ := X.f₀
  A := E.Aux.image Place.prime
  e := E.e
  m_ne := modV_ne _
  m_one := fun h => by
    obtain ⟨v, hv⟩ := X.ne
    exact (prime_prime v).not_dvd_one (h ▸ dvd_modV.2 hv)
  c_pos := X.c_pos
  K_ge := X.K_ge
  irr p hp h z hz := by
    have := X.f₀_irr _ (mem_of_dvd_modV hp h)
    rw [prime_placeOf] at this
    refine this z ?_
    rw [ev_eq_cv, show cv X.f₀ (z : ZMod p) = ((cv X.f₀ z : ℤ) : ZMod p) from
      (cv_map (Int.castRingHom (ZMod p)) _ _).symm]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz
  unit p hp h := by
    have := X.f₀_unit _ (mem_of_dvd_modV hp h)
    rwa [prime_placeOf] at this
  e_pos := E.e_pos
  aux p hp := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    exact ⟨prime_prime v, (E.aux v hv).2.2.1, fun h => (E.aux v hv).1 (dvd_modV.1 h)⟩

variable {X : Fix I B k} {E : Eich I X.V k} {R : Req}

theorem admN_of (hR : (spec X E).Fits R) {D n : ℕ} (hD : D ≠ 0) (hs : D ∣ R.Dw * R.Dh * R.d)
    (hn : n.Prime) (hn' : ¬ n ∣ R.Mf) {N : ℤ} (hN : N.natAbs = D * n) : AdmN I (modV X.V) n N := by
  refine ⟨Int.natAbs_ne_zero.1 (hN ▸ mul_ne_zero hD hn.ne_zero), fun p hp hm hd => ?_⟩
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, hN] at hd
  rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast, hN]
  rcases hp.dvd_mul.1 hd with h | h
  · rcases hR.supp p hp (R.supp p hp (h.trans hs)) with h' | h'
    · exact absurd h' hm
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h'
      exact Or.inl (E.aux v hv).2.2.2
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).1 h
    refine Or.inr ⟨rfl, fun h2 => hn' (R.supp p hp (dvd_trans ?_ hs))⟩
    rw [sq] at h2
    exact (Nat.mul_dvd_mul_iff_right hn.pos).1 h2

theorem adm_of (hR : (spec X E).Fits R) {N : ℕ} {Y : ℝ} (hY : 1000 ≤ Y ^ 2) {f : Cub}
    (M : Member R N Y f) : Adm I (modV X.V) f := by
  obtain ⟨n₁, n₂, h₁, h₂, d₁, d₂, e₁, e₂⟩ := M.cof
  refine ⟨real_root hY M.box, ⟨n₁, admN_of hR R.pos.2.2.1
    ((dvd_mul_left _ _).mul_right _) h₁ (fun h => d₁ (h.mul_right _))
    (N := f.nh) (by rw [e₁]; rfl)⟩, ⟨n₂, admN_of hR R.pos.2.1
    ((dvd_mul_right _ _).mul_right _) h₂ (fun h => d₂ (h.mul_right _))
    (N := f.c) (by rw [← Int.natAbs_neg, e₂]; rfl)⟩⟩

theorem ne_rat {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L} (F : Cf f L w)
    (q : ℚ) : (w : L) ≠ q := by
  rintro h
  refine F.nr q ((Rat.cast_injective (α := L)) ?_)
  have := F.rtL
  rw [h] at this
  simpa [cub] using this

/-- The bridge from `OverR` to `Over`. -/
def OverBr (I : Invol Z) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ψ : L →ₐ[ℚ] Z.D) (w : 𝓞 L) (g : Z.Gamma),
    OverR I ψ w g → I.Over ψ w g

/-- The places that have to be fixed. -/
def bad (I : Invol Z) (B : Finset Place) {level : ℕ} (hl : level ≠ 0) : Finset Place := by
  classical
  exact B ∪ (finite_not_goodPl I).toFinset ∪ (finite_dvd hl).toFinset

theorem back' (br : ∀ (Z : Setup) (I : Invol Z), OverBr I) : BackC := by
  classical
  intro hE hF Z hO hA _
  obtain ⟨I, hF⟩ := hF Z hO
  obtain ⟨B, hE⟩ := hE Z hO hA I
  refine ⟨I, fun level hl => ?_⟩
  obtain ⟨X⟩ := hF (bad I B hl) level
  have sB : B ⊆ X.V := fun v hv => X.sub (by simp [bad, hv])
  have sG : ∀ v ∉ X.V, GoodPl I v := fun v hv =>
    Classical.byContradiction fun h => hv (X.sub (by simp [bad, h]))
  have sL : ∀ v : Place, v.prime ∣ level → v ∈ X.V := fun v hv => X.sub (by simp [bad, hv])
  obtain ⟨E⟩ := hE X.V sB level
  obtain ⟨R, hR⟩ := (spec X E).exists_req
  have hc : (0 : ℝ) < Fintype.card E.Cl := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨R, 1 / Fintype.card E.Cl, by positivity, fun N _ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (100 : ℝ)] with Y hY f M L _ _ w hw ε hε
  have hY' : 1000 ≤ Y ^ 2 := by nlinarith
  have F := cf_of (R.irr f M.cong) hw
  obtain ⟨M₀, hM₀⟩ := X.make f (hR.base f M.cong) (adm_of hR hY' M) L w hw
  obtain ⟨Q, rfl⟩ := exists_qm M₀ (by simpa using ne_rat F 0)
    (fun h => ne_rat F (-1) (by push_cast; linear_combination h))
  have D : DeepV Q X.V level level := ⟨hl, le_rfl, sL, fun v hv => (hM₀ v hv).1,
    fun v hv => (hM₀ v hv).2.1, fun v hv => (sG v hv).s⟩
  obtain ⟨x, y, P, hx, hy⟩ := exists_fam Q E F sG
    (fun v hv => ⟨by simpa using ((hM₀ v hv).1.mono (by omega)).add gd_one, (hM₀ v hv).2.2⟩)
    fun v hv => ⟨(E.aux v hv).2.2.1, E.e_pos,
      hR.aux f M.cong _ (mem_image_of_mem _ hv)⟩
  obtain ⟨T, hT, hd, hg⟩ := exists_many Q E D F.deg P hx hy hε
  refine ⟨T, ?_, hd, fun g hg' => ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hc]; exact_mod_cast hT
  · obtain ⟨ψ, t, e, ho, h⟩ := hg g hg'
    exact ⟨ψ, t, e, br Z I L ψ w g ho, h⟩

end

end CubicSupply.Ob
end
