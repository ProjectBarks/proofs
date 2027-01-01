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

public import FunctionFieldKernel.Orbital.Elt
public import FunctionFieldKernel.Orbital.Arith
public import FunctionFieldKernel.Orbital.Pairs
public import FunctionFieldKernel.Inputs.WalkDef

/-!
# The orbital mass on a given walk
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Orbital

open KernelCore
open Inputs (WalkSys)
open SquareClasses (Pl up ord coe_ne_zero')
open Finset (univ range mem_product mem_range)
open scoped Classical

noncomputable section

variable {Z : Setup}

theorem osm (s : OInt Z.k) (x : Z.D) : s • x = up s • x := (algebraMap_smul Z.k s x).symm

theorem up_mem (s : OInt Z.k) (r : Z.D) : qe r (up s) 0 ∈ Z.O := by
  have := Z.O.smul_mem s Z.isOrder.one_mem
  rwa [osm, ← qe_one r, qe_smul, mul_one, mul_zero] at this

theorem emb_mem {δ : Defect Z} {F : OInt Z.k} {r : Z.D} (he : δ.Embeds (up F) r)
    (x y : OInt Z.k) : qe r (up δ.m₀ * up x) (up δ.m₀ * up y) ∈ Z.O := by
  have := he.2 _ _ (qInt_up F x y)
  rwa [osm, show qelt Z.toAlg r (up x) (up y) = qe r (up x) (up y) from (qe_eq _ _ _).symm,
    qe_smul] at this

/-- An element of `Γ` from a norm-one `x + y r` with an `S`-multiple in `O`. -/
def mkG (hO : OrderApi Z) {F : Z.k} {r : Z.D} (hr : Rt F r) {x y : Z.k}
    (hn : x ^ 2 - F * y ^ 2 = 1) {s : OInt Z.k} (hs : Supp (Z.S : Set (Pl Z.k)) s)
    (hm : up s • qe r x y ∈ Z.O) : Z.Gamma :=
  ⟨hr.el hn, ⟨s, hs, by rwa [osm]⟩, ⟨s, hs, by
    change s • star (qe r x y) ∈ Z.O
    rw [osm, ← KernelCore.Algebra.star_smul']; exact hO.star_mem _ hm⟩⟩

theorem val_conj (h g : Z.Gamma) :
    ((h * g * h⁻¹ : Z.Gamma) : Z.G).val = (h : Z.G).val * (g : Z.G).val * star (h : Z.G).val := rfl

theorem conj_mem {l : Z.Lev} (h : Z.Gamma) {g : Z.Gamma} (hg : g ∈ Z.cong l) :
    h * g * h⁻¹ ∈ Z.cong l := by
  change InIOS Z.O _ l.1 (((h * g * h⁻¹ : Z.Gamma) : Z.G).val - 1)
  have e : ((h * g * h⁻¹ : Z.Gamma) : Z.G).val - 1 =
      (h : Z.G).val * (((g : Z.G).val - 1) * star (h : Z.G).val) := by
    rw [val_conj, sub_mul, one_mul, mul_sub, mul_star, mul_assoc]
  rw [e]
  refine h.2.1.mul_left Z.isOrder ?_
  obtain ⟨s, hs, hs'⟩ := h.2.2
  obtain ⟨t, ht, ht'⟩ : InIOS Z.O _ l.1 ((g : Z.G).val - 1) := hg
  refine ⟨t * s, ht.mul hs, ?_⟩
  rw [← smul_mul_smul_comm]
  generalize t • ((g : Z.G).val - 1) = u at ht'
  generalize s • star (h : Z.G).val = w at hs'
  refine Submodule.smul_induction_on ht' (fun r hr z hz => ?_) (fun z w' hz hw => ?_)
  · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (Z.isOrder.mul_mem _ hz _ hs')
  · rw [add_mul]; exact add_mem hz hw

theorem supp_pow {W : Set (Pl Z.k)} {A : OInt Z.k} (hA : Supp W A) (n : ℕ) : Supp W (A ^ n) :=
  ⟨pow_ne_zero _ hA.1, fun v hv => hA.2 v (v.isPrime.mem_of_pow_mem n hv)⟩

/-- `W.fix` for elements carrying one vertex of the slice through `o` to another. -/
def FixOn (W : WalkSys Z) : Prop :=
  ∀ (g : Z.Gamma) (x : W.V), (∀ v, W.d (some v) W.o x = 0) →
    (∀ v, W.d (some v) W.o (g • x) = 0) → (g : Z.G).val ∈ Z.O

section Mem

variable {B : Fixed Z} {A c z : OInt Z.k} {r : Z.D}

/-- `A (t - 1) = d m₀ (2cz + 2r)`. -/
theorem sub_one_eq (hA : A ≠ 0) {d : OInt Z.k} (hd : c = B.δ.m₀ * d) (r : Z.D) :
    up A • (qe r (tx A c z) (ty A c) - 1) =
      d • qe r (up B.δ.m₀ * up (2 * c * z)) (up B.δ.m₀ * up 2) := by
  have hA' := coe_ne_zero' hA
  have hd' : up c = up B.δ.m₀ * up d := by rw [hd]; exact map_mul _ _ _
  rw [← qe_one r, qe_sub, qe_smul, osm, qe_smul]
  simp only [up, map_mul, map_ofNat, tx, ty] at hd' hA' ⊢
  rw [hd']
  refine qe_congr r ?_ ?_ <;> field_simp <;> ring

theorem exists_t (hO : OrderApi Z) (hM : B.Member A c z) {l : Z.Lev}
    (hc : c ∈ Ideal.span {B.δ.m₀} * l.1) (he : B.δ.Embeds (up (radF A c z)) r)
    (hr : Rt (up (radF A c z)) r) :
    ∃ g : Z.Gamma, (g : Z.G).val = qe r (tx A c z) (ty A c) ∧ g ∈ Z.cong l ∧
      up A • (g : Z.G).val ∈ Z.O := by
  obtain ⟨d, hd, hdc⟩ := Ideal.mem_span_singleton_mul.1 hc
  have hA := hM.params.1
  have h1 := emb_mem he (2 * c * z) 2
  have h2 : up A • (qe r (tx A c z) (ty A c) - 1) ∈ l.1 • Z.O := by
    rw [sub_one_eq (B := B) hA.1 hdc.symm]; exact Submodule.smul_mem_smul hd h1
  have h3 : up A • qe r (tx A c z) (ty A c) ∈ Z.O := by
    have := add_mem (Submodule.smul_le_right h2) (up_mem A r)
    rwa [smul_sub, show qe r (up A) 0 = up A • (1 : Z.D) by
      rw [← qe_one r, qe_smul, mul_one, mul_zero], sub_add_cancel] at this
  exact ⟨mkG hO hr (norm_t hA.1) hA h3, rfl, ⟨A, hA, by rwa [osm]⟩, h3⟩

theorem exists_comm (hO : OrderApi Z) (hM : B.Member A c z) (hA : ∀ v ∈ Z.S, A ∈ v.asIdeal)
    (he : B.δ.Embeds (up (radF A c z)) r) (hr : Rt (up (radF A c z)) r) {g : Z.Gamma}
    (hg : (g : Z.G).val = qe r (tx A c z) (ty A c)) {x y : Z.k}
    (hd : B.δ.DeepUnit (radF A c z) x y) :
    ∃ g' : Z.Gamma, g' * g = g * g' ∧ (g' : Z.G).tr = 2 * x := by
  obtain ⟨n, x', y', ex, ey⟩ := exists_deep hM hA hd
  have hm : up (A ^ n) • qe r x y ∈ Z.O := by
    have := add_mem (up_mem x' r) (emb_mem he 0 y')
    rw [qe_add, ey, ex] at this
    rw [qe_smul]
    convert this using 2 <;> simp
  refine ⟨mkG hO hr hd.1.1 (supp_pow hM.params.1 n) hm, Subtype.ext (SL1.ext ?_), hr.trd_qe x y⟩
  change qe r x y * (g : Z.G).val = (g : Z.G).val * qe r x y
  rw [hg, hr.comm]

end Mem

theorem dens_nonneg (W : WalkData Z) {T : ℕ} (hT : W.T₀ ≤ T) : 0 ≤ W.dens T :=
  le_trans (div_nonneg (div_nonneg W.c_pos.le (by positivity)) (sq_nonneg _)) (W.dens_ge T hT)

/-- The orbital mass, given `W.fix` on the whole slice. -/
theorem orbital_of (hZ : Z.Reduced Z.S) (hO : OrderApi Z) (hC : SqCriteria Z.k) (B : Fixed Z)
    (hB : B.δ.ManyOrbits) (W : WalkSys Z) (hfix : FixOn W) : OrbitalMass B W.toWalkData := by
  obtain ⟨κ, hκ, hP⟩ := hB
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hZ.2.1
  have hl := loss_pos W.M
  refine ⟨κ / loss W.M, W.T₀, div_pos hκ hl, fun T hT l A c z hG hD hc hM L _ _ _ hL hcomp => ?_⟩
  have hA := hM.params.1.1
  have hj : ∀ i, 1 ≤ W.j T i := fun i => (W.far T hT i).1
  have hAm : ∀ v ∈ Z.S, A ∈ v.asIdeal := fun v hv => mem_A hp hA hG hj hv
  have hF' := coe_ne_zero' (F_ne hM)
  have hty := ty_ne hA hM.params.2.1
  obtain ⟨P, hcard, hPe, hPi⟩ := hP _ (embeddable hZ hC hM hL.2.1) (fits hM) L hL hcomp
  have hrt : ∀ r : P, Rt (up (radF A c z)) r.1 := fun r => rt_of hL.2.1 (hPe r r.2).1
  choose t ht htc htO using fun r : P => exists_t hO hM hc (hPe r r.2) (hrt r)
  choose X hX0 hXd hXg using fun r : P => W.axis _ r.1 hF' hM.signs (hPe r r.2).1
  have htr : ∀ r : P, (t r : Z.G).tr = famTr A c z := fun r => by
    rw [SL1.tr, ht, (hrt r).trd_qe, two_tx]
  let R := qreg (radF A c z)
  let I : Finset (P × ℕ) := univ ×ˢ range R
  have hK : ∀ i ∈ I, W.dens T ≤ Crit.kpow W.M.kernel T (X i.1 i.2) (t i.1 • X i.1 i.2) :=
    fun i _ => W.kern T hT _ _ fun k => by
    have hd := hD.2 k
    rcases k with _ | v
    · have h1 : ordInf (famTr A c z) = -(W.j T none : ℤ) := by
        rw [famTr_eq]; exact (log_tr (vinf Z.k) SquareClasses.vinf_two (hj none) hd).2
      rw [hXg i.1 (t i.1) _ _ ((ht i.1).trans (qe_eq _ _ _)), htr, h1]
      simp
    · obtain ⟨h0, h1⟩ := log_tr (v.1.valuation Z.k) (val_two v.1) (hj (some v)) hd
      rw [← famTr_eq] at h0 h1
      exact W.disp (t i.1) v _ (up A) _ (hX0 _ _ v) (coe_ne_zero' hA) (htO i.1)
        (ord_A hp hA hG v).le (by rwa [htr]) (by rw [htr]; exact h1.le)
  have hinj : ∀ i ∈ I, ∀ i' ∈ I, ∀ h : Z.Gamma, h • X i.1 i.2 = X i'.1 i'.2 →
      h * t i.1 * h⁻¹ = t i'.1 → i = i' := by
    rintro ⟨r, m⟩ hi ⟨r', m'⟩ hi' h hx hcj
    simp only [I, mem_product, mem_range] at hi hi'
    have hmem : (h : Z.G).val ∈ Z.O := hfix h (X r m) (hX0 r m) (by rw [hx]; exact hX0 r' m')
    have hc' := congrArg (fun g : Z.Gamma => (g : Z.G).val) hcj
    simp only [val_conj, ht, conj_qe] at hc'
    have hrr := eq_of_qe hty hc'
    obtain rfl : r = r' := Subtype.ext (hPi _ r.2 _ r'.2 h hmem hrr)
    have hcomm : (h : Z.G).val * r.1 = r.1 * (h : Z.G).val := by
      conv_rhs => rw [← hrr]
      rw [mul_assoc, star_mul', mul_one]
    obtain ⟨x, y, e⟩ := (hrt r).centralizer Z.aniso hF' hcomm
    have hn := (h : Z.G).norm_eq
    have htrh : (h : Z.G).tr = 2 * x := by rw [SL1.tr, e, (hrt r).trd_qe]
    have hint := (hO.integral _ hmem).1
    rw [e, (hrt r).nrd_qe] at hn
    rw [show trd (h : Z.G).val = 2 * x from htrh] at hint
    obtain ⟨x', y', rfl, rfl, hn'⟩ := exists_coords hM hn hint
    have hdist := hXg r h _ _ (e.trans (qe_eq _ _ _)) m
    change h • X r m = X r m' at hx
    rw [hx, hXd, htrh, ordInf_two_mul] at hdist
    congr 1
    by_cases hy : y' = 0
    · have hx0 : x' ≠ 0 := by rintro rfl; simp [hy] at hn'
      have hu : IsUnit x' := IsUnit.of_mul_eq_one x' (by rw [← hn', hy]; ring)
      have : pdeg x' = 0 := Polynomial.natDegree_eq_zero_of_isUnit
        (hu.map (RatF.poly (k := Z.k)).symm)
      rw [ordInf_coe hx0, this] at hdist
      omega
    · obtain ⟨v, hv⟩ := exists_dvd_F hM
      obtain ⟨hpos, hle⟩ := qreg_le (F_ne hM) hv hy hn'
      have hx0 : x' ≠ 0 := by rintro rfl; simp [pdeg, toPoly] at hpos
      rw [ordInf_coe hx0] at hdist
      have h1 : m < qreg (radF A c z) := hi.2
      have h2 : m' < qreg (radF A c z) := hi'.2
      omega
  obtain ⟨E, hE, hsum⟩ := exists_of_pairs W.M T I (fun i => t i.1) (fun i => X i.1 i.2) hK hinj
  refine ⟨E, fun g hg => ?_, le_trans ?_ hsum⟩
  · obtain ⟨i, -, h, rfl⟩ := hE g hg
    refine ⟨conj_mem h (htc i.1), (tr_conj _ _).trans (htr i.1), fun x y hd => ?_⟩
    obtain ⟨g', h1, h2⟩ := exists_comm hO hM hAm (hPe _ i.1.2) (hrt i.1) (ht i.1) hd
    refine ⟨h * g' * h⁻¹, ?_, (tr_conj _ _).trans h2⟩
    calc h * g' * h⁻¹ * (h * t i.1 * h⁻¹) = h * (g' * t i.1) * h⁻¹ := by group
      _ = _ := by rw [h1]; group
  · have hI : (I.card : ℝ) = P.card * R := by simp [I]
    rw [hI, hR]
    have := dens_nonneg W.toWalkData hT
    calc κ / loss W.M * W.dens T * (classNumber L * qreg (radF A c z))
        = W.dens T / loss W.M * (κ * classNumber L * R) := by ring
      _ ≤ _ := by gcongr

/-- **Orbital mass.** -/
theorem orbital : Inputs.Contract.Orbital :=
  fun _ hZ hO hC B hB W => orbital_of hZ hO hC B hB W W.fix

end

end Orbital
