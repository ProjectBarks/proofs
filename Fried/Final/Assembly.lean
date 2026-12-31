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

public import Fried.Final.Powers
public import Fried.Final.Statements
public import Fried.HalfModel
public import Fried.SAFContracts
public import Fried.Core.Main
public import Fried.Fields.Main
public import Fried.Pankau.Main
public import Fried.Pankau.DegreeCount

/-! Derivation of the main statements from the contracts. -/

@[expose] public section

namespace Fried

open Set Filter Topology

/-! ### Derivations -/

theorem exists_datum {lam : ℝ} (h : IsBiPerron lam) (hc : OffCircle lam) :
    Nonempty (CyclicDatum (mu lam)) := (Core.forward lam h hc).map Core.canonDatum

theorem exists_datum_self {lam : ℝ} (h : IsBiPerron lam) (hc : OffCircle lam) (hm : mu lam = lam) :
    Nonempty (CyclicDatum lam) := hm ▸ exists_datum h hc

theorem rootOfPenner_of (hA : Contract.CyclicAnosov) {lam : ℝ} (h : IsBiPerron lam)
    (hc : OffCircle lam) : RootOfPenner lam := by
  obtain ⟨D⟩ := exists_datum h hc
  obtain ⟨S, f, hg, hf, hp⟩ := hA _ (Core.IsBiPerron.mu_isBiPerron h).1 D
  exact ⟨S, D.m, f, hg, by have := D.three_le; omega, hf.isPseudoAnosov, hp⟩

theorem pennerPower_of (hA : Contract.CyclicAnosov) {lam : ℝ} (h : IsBiPerron lam)
    (hc : OffCircle lam) : PennerPower lam := by
  obtain ⟨S, m, f, -, hm, hf, hp⟩ := rootOfPenner_of hA h hc
  obtain ⟨k, hk, e⟩ := Core.mu_eq_pow lam
  refine ⟨k * m, Nat.mul_pos hk hm, S, hpow f m, ?_, hp⟩
  rw [pow_mul, ← e]
  exact hf.pow hm

theorem homotopic_hcomp_map {S : Surface} {V : Type} {t t' : V → S ≃ₜ S}
    (h : ∀ v, Homotopic (t v) (t' v)) (w : List V) :
    Homotopic (hcomp (w.map t)) (hcomp (w.map t')) := by
  suffices ∀ g g' : S ≃ₜ S, Homotopic g g' → Homotopic ((w.map t).foldl (fun g h => g.trans h) g)
      ((w.map t').foldl (fun g h => g.trans h) g') from this _ _ (.refl _)
  induction w with
  | nil => exact fun _ _ h => h
  | cons v w ih => exact fun g g' hg => ih _ _ (hg.comp (h v))

/-- The stretch factor of a pseudo-Anosov map arising from Penner's construction is the
spectral radius of its Penner matrix. -/
def PennerStretch : Prop :=
  ∀ (S : Surface) (f : S ≃ₜ S) (ρ : ℝ), IsPseudoAnosov f ρ → ArisesFromPenner f →
    ∃ (a b : ℕ) (P : PennerMap S (Fin a) (Fin b)), 0 < a ∧ 0 < b ∧ GraphConnected P.inter ∧
      PennerRadius P.inter P.word ρ

theorem pennerStretch_of (hG : Contract.PennerGrowth) (hI : Contract.GrowthInvariance) :
    PennerStretch := by
  rintro S f lam hf ⟨a, b, P, hP⟩
  obtain ⟨ha, hb, hconn, ρ, hρ, hrad, hgr⟩ := hG S a b P
  obtain rfl := hI S f P.prod lam ρ a b P.toFillingPair hf hP (by linarith) hgr
  exact ⟨a, b, P, ha, hb, hconn, hrad⟩

theorem pennerStretch_of_model (hN : Contract.PennerNormalForm) (hG : Contract.ModelGrowth)
    (hI : Contract.ModelInvariance) : PennerStretch := by
  rintro S f lam hf ⟨a, b, P, hP⟩
  obtain ⟨Q, G, R, hΩ, ht⟩ := hN S a b P
  obtain ⟨ha, hb, hconn, t, core, ρ, hs, hcore, hρ, hrad, hgr, hv⟩ := hG a b Q G S R P.word P.covers
  have hfg : Homotopic f (hcomp (P.word.map t)) :=
    hP.trans (homotopic_hcomp_map (fun v => ht v _ (hs v)) P.word)
  obtain rfl := hI a b Q G S R t core P.word f lam ρ hs hcore P.covers hf hfg hρ hrad hgr hv
  rw [hΩ] at hconn hrad
  exact ⟨a, b, P, ha, hb, hconn, hrad⟩

theorem offCircle_of (hC : PennerStretch) {lam : ℝ} (h : IsBiPerron lam) (hp : PennerPower lam) :
    OffCircle lam := by
  obtain ⟨k, hk, S, f, hf, hpen⟩ := hp
  obtain ⟨a, b, P, ha, hb, hconn, hrad⟩ := hC S f _ hf hpen
  exact Core.converse a b P.inter P.word _ ha hb P.covers hconn hrad lam k h hk rfl

theorem theoremA_of (hA : Contract.CyclicAnosov) (hC : PennerStretch) : TheoremA :=
  fun _ h => ⟨⟨pennerPower_of hA h, offCircle_of hC h⟩, rootOfPenner_of hA h⟩

theorem stretchPower_of_offCircle (hA : Contract.CyclicAnosov) {lam : ℝ} (h : IsBiPerron lam)
    (hc : OffCircle lam) : StretchPower lam := by
  obtain ⟨k, hk, S, f, hf, -⟩ := pennerPower_of hA h hc
  exact ⟨k, hk, S, f, hf⟩

theorem corollaryB_of (hA : Contract.CyclicAnosov) (hT : Contract.ThurstonGeometry) :
    CorollaryB := by
  intro lam h
  have key : OffCircle lam ∨ RealOrCircle lam → StretchPower lam := by
    rintro (hc | hc)
    · exact stretchPower_of_offCircle hA h hc
    · obtain ⟨k, hk, hr⟩ := Pankau.pankau lam h hc
      exact ⟨k, hk, hT _ hr⟩
  exact ⟨key, fun hd => key (Pankau.degreeCount lam h hd)⟩

theorem corollaryC_of (hA : Contract.CyclicAnosov) : CorollaryC := by
  intro K hK
  obtain ⟨α, h, hc, hm, rfl⟩ := Fields.fields K hK
  obtain ⟨D⟩ := exists_datum_self h hc hm
  obtain ⟨S, f, -, hf, -⟩ := hA α h.1 D
  exact ⟨S, f, α, hf.isPseudoAnosov, rfl⟩

theorem corollaryD_of (hA : Contract.CyclicAnosov) (hY : Contract.Yazdi) : CorollaryD := by
  intro N
  obtain ⟨α, h, hc, hm, hd, hpf⟩ := hY N
  obtain ⟨D⟩ := exists_datum_self h hc hm
  obtain ⟨S, f, -, hf, -⟩ := hA α h.1 D
  exact ⟨α, ⟨S, f, hf.isPseudoAnosov⟩, hd, hpf⟩

theorem remark62_of (hA : Contract.CyclicAnosov) : Remark62 := by
  intro K hK h3
  obtain ⟨α, h, hc, hm, h1, h2⟩ := Fields.fieldsSAF K hK h3
  obtain ⟨D⟩ := exists_datum_self h hc hm
  obtain ⟨S, f, -, hf, -⟩ := hA α h.1 D
  exact ⟨S, f, α, hf, h1, h2⟩

theorem cyclicAnosov_of_flat (hA : Contract.CyclicAnosovFlat) : Contract.CyclicAnosov := by
  intro x hx D
  obtain ⟨S, f, F, hg, ht, hf, hp, -⟩ := hA x hx D
  exact ⟨S, f, hg, ⟨hx, F, ht, hf⟩, hp⟩

theorem remark62SAF_of (hA : Contract.CyclicAnosovFlat) (hV : Contract.SAFVanishes) :
    Remark62SAF := by
  intro K hK h3
  obtain ⟨α, h, hc, hm, h1, h2⟩ := Fields.fieldsSAF K hK h3
  obtain ⟨D⟩ := exists_datum_self h hc hm
  obtain ⟨S, f, F, -, ht, hf, -, hs⟩ := hA α h.1 D
  exact ⟨S, f, α, F, h.1, ht, hf, h1, h2, hV α h hm (h2.trans h1.symm) S F hs⟩

end Fried
