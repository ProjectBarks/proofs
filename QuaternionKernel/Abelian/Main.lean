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

public import QuaternionKernel.Abelian.Concrete
public import QuaternionKernel.Contracts

/-!
# The abelian window: export of `QuaternionKernel.Contract.Abelian`
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open NumberField Finset

noncomputable section

variable {Z : Setup}

theorem kapi_of (h : CongApi Z) : KApi Z where
  mul v n g g' hg hg' := by
    obtain ⟨H, hH, -⟩ := h.subgroup v n
    exact (hH _).1 (H.mul_mem ((hH _).2 hg) ((hH _).2 hg'))
  inv v n g hg := by
    obtain ⟨H, hH, -⟩ := h.subgroup v n
    exact (hH _).1 (H.inv_mem ((hH _).2 hg))
  conj v n c g hc hg := by
    obtain ⟨H, hH, hconj⟩ := h.subgroup v n
    exact (hH _).1 (hconj c g hc ((hH _).2 hg))

variable {v : Place Z.k}

/-- The identification given by the local theory. -/
def splOf (P : SplitLoc Z v) : Spl Z v := ⟨P.e, fun n g => (P.mem_K n _).symm.trans (P.mem_K_iff n g)⟩

theorem shallow_of_sl {h2 : Local.rc (Kv v) ≠ 2} {g : SL2v v} (h : SLShallow g) :
    (locOf (Kv v) h2).Shallow g := by
  obtain ⟨c, d, ω, hc, hd, ⟨h00, h11, h01, h10⟩, hu, rfl⟩ := h
  have hω : ω ≠ 0 := by
    rintro rfl
    have := d.2
    rw [Matrix.det_fin_two] at this
    simp only [ent] at h00 h01
    rw [h00, h01] at this
    simp at this
  obtain rfl : d = Local.dg (Units.mk0 ω hω) :=
    Local.ext2 h00 h01 h10 (h11.trans (Local.dg_11 (Units.mk0 ω hω)).symm)
  exact shallow_of (h2 := h2) hc (Local.unit_of_dg_mem_K hd) (Local.not_sm_of_unit hu)

theorem resChar_ne {l : ℕ} (h : (l : 𝓞 Z.k) ∉ v.asIdeal) : resChar v ≠ l := by
  rintro rfl
  have hp : (Local.rc (Kv v)).Prime := Fact.out
  have hd : Ideal.absNorm v.asIdeal ∣ Local.rc (Kv v) ^ Module.finrank ℤ (𝓞 Z.k) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 Z.k)]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (Local.rc_mem v))
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 hd
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne' hf
  rw [resChar, resCard, hf, hp.pow_minFac hf0] at h
  exact h (Local.rc_mem v)

theorem prodV_eq (Qv : Finset (Place Z.k)) : prodV Qv = ppow Qv fun _ => 1 := by
  simp [prodV, ppow]

theorem adm_facts {B : Fixed Z} (h : B.Adm v) : v ∉ Z.S ∧ ¬ Z.Ram v ∧ OddRes v :=
  ⟨fun hS => h.1 (B.S_sub hS), fun hr => h.1 (B.q₀_sub v (B.ram_sub v hr)).1,
    fun h2 => h.1 (B.small v (by
      simpa [show (6 : 𝓞 Z.k) = 2 * 3 by norm_num] using v.asIdeal.mul_mem_right 3 h2))⟩

variable {hK : KApi Z} {X : Completion Z} {hc : IsCompact (X.C : Set X.E)} {l : ℕ}
  [Fact l.Prime] {Qv : Finset (Place Z.k)} {mfix : Z.Lev} {C₁ R : ℝ}

/-- A moving place with the identification given by the local theory. -/
def ptOf (P : SplitLoc Z v) (out : v ∉ Z.S) (h2 : OddRes v) (hl : (l : 𝓞 Z.k) ∉ v.asIdeal)
    (hm : v ∈ Mov X hc l) : Pt hK X hc l v :=
  ⟨out, splOf P, (Local.rc_ne_two_iff _).2 h2, hl,
    (nonempty_seed hK ⟨v, out⟩ (splOf P) _ hm).some⟩

/-- The window in the form of the contract. -/
def toWindow (P : ∀ v : Qv, SplitLoc Z v.1) (t : ∀ v : Qv, Pt hK X hc l v.1)
    (ht : ∀ v, (t v).P.e = (P v).e) (hapi : X.Api)
    (W : CWin hK t mfix Crit.width C₁ R) : AbWindow X l Qv mfix C₁ R where
  lev := W.lev
  lev_le := W.lev_le
  dvd_lev := by rw [prodV_eq]; exact W.dvd_lev
  Y := W.Y
  char := W.char
  ext := W.ext
  fixes := W.fixes
  rank := by
    rintro s ⟨v, hv, hs⟩
    refine W.rank (X.ofG s) ⟨v, hv⟩ ((hapi.mem_gamma s).1 s.2) ?_
    have h := shallow_of_sl (h2 := (t ⟨v, hv⟩).h2) (((P ⟨v, hv⟩).shallow_iff s).2 hs)
    rw [← ht] at h
    rwa [← X.θ_ι s ⟨v, (t ⟨v, hv⟩).out⟩] at h

theorem not_central (hnc : NoCentral Z) {y : W (extOf X hc) l} {c : X.C} (hy : y.1 c ≠ 0) :
    ¬ X.Central (layer (extOf X hc) l) := fun hcen => by
  have hmem : (c : X.E) ∈ layer (extOf X hc) l := by
    rw [hnc X _ (isLayer (X := extOf X hc) (l := l)) hcen]; exact c.2
  exact hy (mem_layer.1 hmem y)

theorem exists_abWindows (hK : KApi Z) (hapi : X.Api)
    (hloc : ∀ v : Place Z.k, v ∉ Z.S → ¬ Z.Ram v → OddRes v → Nonempty (SplitLoc Z v))
    (hnc : NoCentral Z) {B : Fixed Z} (hmov : MovingSet B) {m : ℕ} (hm : B.r < m)
    {y : W (extOf X hc) l} {c : X.C} (hy : y.1 c ≠ 0) :
    ∃ (Qv : Finset (Place Z.k)) (mfix : Z.Lev) (C₁ R₀ : ℝ),
      B.AdmSet m Qv ∧ (∀ v ∈ Qv, resChar v ≠ l) ∧ PrimeTo Qv mfix.1 ∧ 1 ≤ C₁ ∧
        ∀ R : ℝ, R₀ ≤ R → Nonempty (AbWindow X l Qv mfix C₁ R) := by
  have hl : l.Prime := Fact.out
  have hN : X.IsLayer (layer (extOf X hc) l) := isLayer (X := extOf X hc) (l := l)
  have hZ : ∀ v, B.Adm v → v ∉ Mov X hc l → X.InZ (layer (extOf X hc) l) v :=
    fun v hv hnm => ⟨(adm_facts hv).1, (adm_facts hv).2.1, inZ_of_not_mov (v := ⟨v, (adm_facts hv).1⟩) hnm⟩
  obtain ⟨Qv, hQ, hQ'⟩ := hmov X _ hN (not_central hnc hy) (Mov X hc l) hZ m hm.le
    (above Z.k l)
  have hA : ∀ v : Qv, v.1 ∉ Z.S ∧ ¬ Z.Ram v.1 ∧ OddRes v.1 := fun v => adm_facts (hQ.2.1 v.1 v.2)
  have hl' : ∀ v ∈ Qv, (l : 𝓞 Z.k) ∉ v.asIdeal := fun v hv h =>
    (hQ' v hv).2 ((mem_above hl.ne_zero).2 h)
  obtain ⟨P⟩ : Nonempty (∀ v : Qv, SplitLoc Z v.1) :=
    ⟨fun v => (hloc v.1 (hA v).1 (hA v).2.1 (hA v).2.2).some⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ v : Qv, Pt hK X hc l v.1, ∀ v, (t v).P.e = (P v).e :=
    ⟨fun v => ptOf (P v) (hA v).1 (hA v).2.2 (hl' v.1 v.2) (hQ' v.1 v.2).1, fun _ => rfl⟩
  obtain ⟨mfix, C₁, R₀, hprime, hC, hW⟩ := exists_cwins t Crit.width ceil_sqrt_le
  exact ⟨Qv, mfix, C₁, R₀, hQ, fun v hv => resChar_ne (hl' v hv), ⟨mfix.2.1, hprime⟩,
    hC, fun R hR => (hW R hR).map (toWindow P t ht hapi)⟩

/-- **The abelian window.** -/
theorem abelian : QuaternionKernel.Contract.Abelian := by
  rintro Z - ⟨-, -, -, hcong, hapi⟩ ⟨-, hloc⟩ ⟨hnc, hmov⟩ B X m hm hnp
  obtain ⟨l, hl, y, c, hy⟩ := exists_char (X := extOf X (hapi X).compact_C) hnp
  have := Fact.mk hl
  obtain ⟨Qv, mfix, C₁, R₀, h⟩ := exists_abWindows (kapi_of hcong) (hapi X) hloc hnc (hmov B) hm hy
  exact ⟨l, Qv, mfix, C₁, R₀, hl, h⟩

end

end QuaternionKernel.Abelian
