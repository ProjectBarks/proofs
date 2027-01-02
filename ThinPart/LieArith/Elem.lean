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

public import ThinPart.LieArith.Probe
public import ThinPart.LieArith.Height
public import ThinPart.LieArith.Datum

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # A short element with anisotropic centralizer and its torus datum -/

open Shared GapTheory Real NumberField
open OrbitGeom (Pl plSet famSet)
open Shared.Torus (Datum)

attribute [local instance] Classical.propDecidable

variable {A : Amb} {P : Arith A}

/-- A strongly regular element `γ` of `Γ` whose centralizer `G` is an anisotropic torus, split
over `L`, together with the datum `T` of that torus. The root system, the frame and the torus
point of `γ` are `G.S`, `G.R` and `G.z`. -/
structure Elem (r : Rat P) (n : ℕ) (E : ℝ) where
  γ : P.Γ
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [alg : Algebra P.k L]
  [gal : IsGalois P.k L]
  G : GTor P.simple.2.1 L (r.σ γ)
  two_le : 2 ≤ G.S.r
  T : Datum P.k L
  hm : T.m = G.S.m
  valid : T.Valid n
  q_lt : T.q < T.rank
  rank_eq : T.rank = G.S.r
  disc : log (|(discr L : ℝ)| / |(discr P.k : ℝ)| ^ finrank P.k L) ≤ E
  mem : ∀ y, T.Mem y ↔ ∃ w, y = G.S.ev w ∘ finCongr hm
  mem₁ : ∀ y, T.Mem₁ y → ∃ w, G.S.InQ w ∧ y = G.S.ev w ∘ finCongr hm
  isPt : ∀ x : Fin T.m → Lˣ, T.IsPt x ↔ ∃ (w : Fin G.S.r → Lˣ) (a : (Mat P.D P.k)ˣ),
    (a : Mat P.D P.k).map (algebraMap P.k L) = G.R.T w ∧
      ∀ i, x i = mono w (G.S.A (finCongr hm i))
  isAut : ∀ g, G.S.IsAut ((finCongr hm).permCongr (T.π g))
  π_eq : ∀ g i, finCongr hm (T.π g i) = G.π g (finCongr hm i)

attribute [instance] Elem.field Elem.nf Elem.alg Elem.gal

namespace Elem
variable {r : Rat P} {n : ℕ} {E : ℝ} (X : Elem r n E)

/-- The root system. -/
abbrev S : RSys := X.G.S
/-- The root frame. -/
abbrev F : RFr X.S (P.ck.map (algebraMap P.k X.L)) := X.G.R
/-- The torus point of `γ`. -/
abbrev z : Fin X.S.r → X.Lˣ := X.G.z
/-- The identification of coordinates. -/
abbrev e : Fin X.T.m ≃ Fin X.S.m := finCongr X.hm
theorem reg : RFr.SReg (S := X.S) X.z := X.G.reg
theorem eq : (r.σ X.γ).map (algebraMap P.k X.L) = X.F.T X.z := X.G.eq

end Elem

/-- The bound on the sizes in the datum. -/
def elemN (n : ℕ) : ℕ := (n + 4) * n.factorial

theorem exists_few {r : Rat P} {γ : P.Γ} (G : TorOf r γ) :
    ∃ E : Finset (SF (r.σ γ) →+* ℂ), E.card ≤ elemN A.n ∧
      ∀ w, G.Rat' w → ∀ τ ∉ E, ∀ i, ‖τ (((mono w (G.S.A i) : _ˣ) : SF (r.σ γ)))‖ = 1 := by
  let L := SF (r.σ γ)
  refine ⟨univ.image fun p : Pl P.pr × (L ≃ₐ[P.k] L) =>
    (ComplexEmbedding.lift L (p.1 : P.k →+* ℂ)).comp (p.2.symm : L →+* L), ?_,
    fun w hw τ hτ i => norm_eq_one_of_notMem G (fun h => hτ ?_) hw i⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := L ≃ₐ[P.k] L),
      IsGalois.card_aut_eq_finrank]
    exact Nat.mul_le_mul ((card_pl_le P).trans (Nat.le_add_right _ _)) (finrank_SF_le G)
  · let σ : Pl P.pr := ⟨_, OrbitGeom.mem_plSet.1 h⟩
    obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := P.k)
      (ComplexEmbedding.lift L (σ : P.k →+* ℂ)) τ (ComplexEmbedding.lift_comp_algebraMap _ _)
    exact mem_image.2 ⟨(σ, g), mem_univ _, hg⟩

theorem smallC_gtor {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L]
    {c : Bracket D k} (hc : IsAbsSimple c) {g : Mat D k} (G : GTor hc.2.1 L g)
    (h : 2 ≤ G.S.r) : SmallC G.S.C :=
  have := isSimple_sbrAt hc (algebraMap k L)
  smallC_rsysOf G.C.b h

/-- The element attached to a short strongly regular `γ` with anisotropic centralizer. -/
theorem exists_elem {r : Rat P} {γ : P.Γ} (G : TorOf r γ) (hD : 3 < P.D) (hA : G.Aniso)
    {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : OrbitGeom.displ (γ : A.G) x ≤ R) :
    ∃ X : Elem r (elemN A.n) (discC A.n * (R + P.deg)), X.γ = γ := by
  have hcard := G.R.card_eq
  have hDn := dim_le_n P
  have h2 : 2 ≤ G.S.r := two_le_r_rsysOf G.C.b (by
    change 3 < G.S.r + G.S.m; omega)
  obtain ⟨e, he, hen, ⟨W⟩⟩ := nonempty_auxW_of_smallC (smallC_gtor P.simple G h2) _ G.actHom_Q
  have hN : A.n + 4 ≤ elemN A.n := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hN' : A.n.factorial ≤ elemN A.n := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨{ γ := γ, L := SF (r.σ γ), G := G, two_le := h2, T := G.datum W, hm := rfl,
            valid := G.valid_datum W ((finrank_SF_le G).trans hN') (by omega) he (by omega) hA
              (exists_few G),
            q_lt := (G.rank_datum W).symm ▸ W.lt, rank_eq := G.rank_datum W, disc := ?_,
            mem := G.mem_datum W, mem₁ := fun _ => G.mem₁_datum W, isPt := fun x => ?_,
            isAut := G.isAut, π_eq := fun _ _ => rfl }, rfl⟩
  · rw [relDisc_eq_div]; exact log_relDisc_le_of_displ G hR hx
  · refine (G.isPt_datum W x).trans ?_
    refine exists_congr fun w => ?_
    rw [← G.exists_down_iff]
    exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, congrFun h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, funext h⟩⟩

/-- The degree of the probe. -/
def elemQ (n : ℕ) : ℕ := adeg n n (nmax n n)

/-- The probe supplying one short element with anisotropic centralizer. -/
def elemProbe (A : Amb) : ProbeR A fun D => 3 < D where
  q := elemQ A.n
  M := 1
  len := lenR A (elemQ A.n)
  len_nonneg := Nat.cast_nonneg _
  ok {P} _ s := 3 < P.D ∧ atest P (hmax P) (s 0) ≠ 0
  avail {P} r hD R x hR hx := by
    have h1 := dim_le_n P
    have h2 := card_pl_le P
    have h3 : hmax P ≤ nmax A.n A.n := (Nat.findGreatest_le _).trans (Nat.pow_le_pow_left h1 _ |>.trans (Nat.pow_le_pow_right A.adm.1 (by gcongr)))
    obtain ⟨γ, hγ, ht⟩ := exists_of_pf r hR hx (pf.mono (adeg_mono h1 h2 h3) (pf_atest _))
      exists_atest
    refine ⟨fun _ => γ, ⟨hD, ht⟩, fun _ => hγ.trans ?_⟩
    have := P.one_le_deg
    gcongr
    linarith

/-- A short strongly regular element with anisotropic centralizer. -/
theorem elemC (A : Amb) : ∃ (P0 : ProbeR A fun D => 3 < D) (n : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (P : Arith A) (r : Rat P) (s : Fin P0.M → P.Γ) (R : ℝ), 0 ≤ R → P0.ok r s →
      (∃ x ∈ famSet s R, r.Seen R x) → ∃ X : Elem r n (C * (R + P.deg)), ∃ i, X.γ = s i := by
  refine ⟨elemProbe A, elemN A.n, discC A.n, discC_nonneg _, ?_⟩
  rintro P r s R hR ⟨hD, ht⟩ ⟨x, hx, -⟩
  let i : Fin 1 := 0
  have h1 : rtest P (s i) ≠ 0 := (mul_ne_zero_iff.1 ht).1
  rw [rtest, regTest_lrep] at h1
  obtain ⟨G, hm⟩ := regTest_rat r (s i) ((map_ne_zero _).1 h1)
  obtain ⟨X, hX⟩ := exists_elem G hD (aniso_of_atest G hm ht) hR (hx i)
  exact ⟨X, i, hX⟩

end

end LieArith
