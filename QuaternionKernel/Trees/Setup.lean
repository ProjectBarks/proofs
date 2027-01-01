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

public import QuaternionKernel.Trees.Arith
public import QuaternionKernel.Trees.Reach
public import QuaternionKernel.Algebra.Comp

/-!
# The trees of a `Setup`

For a `Setup Z` whose algebra splits at every place of `S`, `TZ Z` is the product of the
Bruhat-Tits trees at the places of `S` and `sys Z` records splittings under which `O`
becomes `M₂(O_v)`.
-/

@[expose] public section

namespace QuaternionKernel.Trees

open NumberField IsDedekindDomain
open QuaternionKernel.Algebra (coord ofCoord bas sum_bas coord_ofCoord coord_sub coord_qmap coord_smul
  qmap_smul qmap_bas gsmul IsLat locz)

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Generalities -/

section Gen
variable {k : Type} [Field k] [NumberField k] {a b : k}

theorem a_ne_of_aniso (h : Aniso a b) : a ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imI) (h ⟨0, 1, 0, 0⟩ (by simp [nrd, e])))

theorem b_ne_of_aniso (h : Aniso a b) : b ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imJ) (h ⟨0, 0, 1, 0⟩ (by simp [nrd, e])))

theorem inOS_of_mem {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    (hx : x ∈ O) : InOS O W x := ⟨1, supp_one, by rwa [one_smul]⟩

theorem inOS_add {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x y : Quat a b}
    (hx : InOS O W x) (hy : InOS O W y) : InOS O W (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  exact add_mem (by rw [mul_comm, mul_smul]; exact O.smul_mem _ hx)
    (by rw [mul_smul]; exact O.smul_mem _ hy)

theorem inOS_neg {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    (hx : InOS O W x) : InOS O W (-x) :=
  let ⟨s, hs, h⟩ := hx; ⟨s, hs, by rw [smul_neg]; exact neg_mem h⟩

theorem inOS_smul {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    (r : 𝓞 k) (hx : InOS O W x) : InOS O W (r • x) :=
  let ⟨s, hs, h⟩ := hx; ⟨s, hs, by rw [smul_comm]; exact O.smul_mem _ h⟩

/-- Dividing by an integer supported on `W` preserves `O_W`. -/
theorem inOS_inv_smul {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    {t : 𝓞 k} (ht : Supp W t) (hx : InOS O W x) : InOS O W ((t : k)⁻¹ • x) := by
  obtain ⟨s, hs, h⟩ := hx
  refine ⟨s * t, hs.mul ht, ?_⟩
  rwa [mul_smul, gsmul t, smul_inv_smul₀ (coe_ne ht.1)]

theorem inOS_of_smul {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    {t : 𝓞 k} (ht : Supp W t) (hx : InOS O W (t • x)) : InOS O W x :=
  let ⟨s, hs, h⟩ := hx; ⟨s * t, hs.mul ht, by rwa [mul_smul]⟩

variable (W : Set (Place k)) in
/-- `O_W` as a subring. -/
def osRing {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O) : Subring (Quat a b) where
  carrier := {x | InOS O W x}
  mul_mem' hx hy := InOS.mul hO hx hy
  one_mem' := inOS_of_mem hO.one_mem
  add_mem' := inOS_add
  zero_mem' := inOS_of_mem O.zero_mem
  neg_mem' := inOS_neg

theorem alg_mem {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O) (r : 𝓞 k) :
    algebraMap k (Quat a b) r ∈ O := (Algebra.isOrder_iff.1 hO).sc_mem ⟨r, rfl⟩

theorem isLat_of {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O) : IsLat O :=
  (Algebra.isOrder_iff.1 hO).toIsLat

/-- `SL₁ → Dˣ`. -/
def toU {R : Type} [CommRing R] {a b : R} : SL1 a b →* (Quat a b)ˣ :=
  ({ toFun := SL1.val, map_one' := rfl, map_mul' := fun _ _ => rfl } : SL1 a b →* Quat a b).toHomUnits

@[simp] theorem coe_toU {R : Type} [CommRing R] {a b : R} (g : SL1 a b) :
    (toU g : Quat a b) = g.val := rfl

theorem coe_toU_inv {R : Type} [CommRing R] {a b : R} (g : SL1 a b) :
    (((toU g)⁻¹ : (Quat a b)ˣ) : Quat a b) = star g.val := rfl

theorem mbd_zero_iff {v : Place k} {A : M2 (Kv v)} : MBd 0 A ↔ Algebra.MInt A :=
  forall_congr' fun _ => forall_congr' fun _ => bd_zero_iff.trans Algebra.nle_one_iff.symm

theorem mbd_sum {K ι : Type} [Field K] [DVal K] {n : ℤ} (s : Finset ι) (f : ι → M2 K)
    (h : ∀ i ∈ s, MBd n (f i)) : MBd n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MBd n) (fun _ _ => MBd.add) (mbd_zero n) h

/-- Linear maps from `D_v` to matrices are bounded. -/
theorem exists_bound_toM {v : Place k} {a b : Kv v} (f : Quat a b →ₗ[Kv v] M2 (Kv v)) :
    ∃ B : ℤ, ∀ (n : ℤ) (x : Quat a b), (∀ j, Bd n (coord x j)) → MBd (n + B) (f x) := by
  choose c hc using fun j : Fin 4 => exists_mbd (f (bas j))
  obtain ⟨B, hB⟩ := Finite.exists_le c
  refine ⟨B, fun n x hx => ?_⟩
  rw [← sum_bas x, map_sum]
  exact mbd_sum _ _ fun j _ => by
    rw [map_smul]; exact mbd_smul_of_le (hx j) ((hc j).mono (hB j))

end Gen

/-! ### The splittings -/

/-- `D` splits at every place of `S`. -/
class Split (Z : Setup) : Prop where
  not_ram : ∀ v ∈ Z.S, ¬ Z.Ram v

theorem Split.of_inScope {Z : Setup} (h : Z.InScope Z.S) : Split Z := ⟨h.1⟩

theorem Split.of_reduced {Z : Setup} (h : Z.Reduced Z.S) : Split Z := ⟨h.1⟩

variable (Z : Setup)

/-- The completions at the places of `S`. -/
abbrev FZ (i : Z.S) : Type := Kv i.1

/-- `Tr`, the product of the trees at the places of `S`. -/
abbrev TZ : Type := Tr (FZ Z)

/-- `G_f`. -/
abbrev GfZ : Type := Gf (FZ Z)

theorem qs_eq : qs (FZ Z) = fun i => Ideal.absNorm i.1.asIdeal := funext fun i => qcard_eq i.1

theorem ordF_eq (i : Z.S) (c : Z.k) : ordF (FZ Z) i c = ordv i.1 c := by
  rw [ordF, ex_emb, neg_neg]

theorem exists_splitting {v : Place Z.k} (hv : ¬ Z.Ram v) :
    ∃ e : Z.Dv v ≃ₐ[Kv v] M2 (Kv v), ∀ x ∈ Z.O, MBd 0 (e (Z.loc v x)) := by
  have ha : emb v Z.a ≠ 0 := (map_ne_zero _).2 (a_ne_of_aniso Z.aniso)
  have hb : emb v Z.b ≠ 0 := (map_ne_zero _).2 (b_ne_of_aniso Z.aniso)
  have hs : Algebra.Splits (emb v Z.a) (emb v Z.b) := by
    rw [Algebra.splits_iff_isotropic ha hb]
    unfold Alg.Ram Aniso at hv
    push Not at hv
    obtain ⟨x, h1, h2⟩ := hv
    exact ⟨x, h2, h1⟩
  obtain ⟨e⟩ := (Algebra.splits_iff_equiv ha hb).1 hs
  obtain ⟨e', he'⟩ := Algebra.exists_le_matOrd e ((Algebra.isOrder_iff.1 Z.isOrder).isOrder_comp v)
  exact ⟨e', fun x hx => mbd_zero_iff.2 (he' (Algebra.mem_comp hx))⟩

variable [Split Z]

/-- The splitting `D_v ≃ M₂(k_v)` carrying `O` into `M₂(O_v)`. -/
def spl (i : Z.S) : Z.Dv i.1 ≃ₐ[Kv i.1] M2 (Kv i.1) :=
  (exists_splitting Z (Split.not_ram i.1 i.2)).choose

/-- `D → M₂(k_v)`. -/
def rho (i : Z.S) : Z.D →ₐ[Z.k] M2 (Kv i.1) where
  toRingHom := (spl Z i).toRingEquiv.toRingHom.comp (Z.loc i.1)
  commutes' c := by
    change spl Z i (qmap (emb i.1) (Algebra.sc c)) = _
    rw [Algebra.qmap_sc, Algebra.sc_eq, AlgEquiv.commutes]; rfl

theorem rho_apply (i : Z.S) (x : Z.D) : rho Z i x = spl Z i (Z.loc i.1 x) := rfl

/-- The system of splittings of `Z`. -/
def sys : Sys Z.k Z.D (FZ Z) where
  ρ := rho Z
  nrd := nrd
  trd := trd
  det_ρ i x := by rw [rho_apply, Algebra.equiv_det]; exact nrd_qmap _ x
  tr_ρ i x := by
    rw [rho_apply, tr, ← Matrix.trace_fin_two, Algebra.equiv_trace]; exact Algebra.trd_qmap _ x
  OS := osRing (Z.S : Set (Place Z.k)) Z.isOrder

variable {Z}

@[simp] theorem sys_ρ (i : Z.S) : (sys Z).ρ i = rho Z i := rfl
@[simp] theorem sys_nrd (x : Z.D) : (sys Z).nrd x = nrd x := rfl
@[simp] theorem sys_trd (x : Z.D) : (sys Z).trd x = trd x := rfl
theorem mem_OS {x : Z.D} : x ∈ (sys Z).OS ↔ Z.InS x := Iff.rfl

theorem mbd_rho {x : Z.D} (hx : x ∈ Z.O) (i : Z.S) : MBd 0 (rho Z i x) :=
  (exists_splitting Z (Split.not_ram i.1 i.2)).choose_spec x hx

/-! ### Approximation -/

variable (Z) in
theorem exists_approx (A : ∀ i : Z.S, M2 (Kv i.1)) (n : Z.S → ℤ) :
    ∃ y, Z.InS y ∧ ∀ i, MBd (n i) (rho Z i y - A i) := by
  obtain ⟨r, hr, hrO⟩ := (isLat_of Z.isOrder).exists_scale_le
  set c : Z.k := algebraMap (𝓞 Z.k) Z.k r with hc
  let z : ∀ i : Z.S, Z.Dv i.1 := fun i => (spl Z i).symm (A i)
  choose B hB using fun i : Z.S => exists_bound_toM (spl Z i).toLinearMap
  obtain ⟨s, hs, hsv⟩ := exists_supp_ge Z.S fun i =>
    ordv i.1 c + ∑ j : Fin 4, |ex (coord (z i) j)|
  have hs0 := coe_ne hs.1
  -- `d` is the scaling from integral coordinates to `y`
  set d : Z.k := c / s with hd
  have hd0 : d ≠ 0 := div_ne_zero hr hs0
  have hdv : ∀ i : Z.S, ex (emb i.1 d) = ordv i.1 s - ordv i.1 c := fun i => by
    rw [ex_emb, hd, ordv_div _ hr hs0]; ring
  have hde : ∀ i : Z.S, emb i.1 d ≠ 0 := fun i => (map_ne_zero _).2 hd0
  have hint : ∀ (i : Z.S) j, Bd 0 ((emb i.1 d)⁻¹ * coord (z i) j) := fun i j => by
    have h1 := hsv i
    have h2 : |ex (coord (z i) j)| ≤ ∑ j : Fin 4, |ex (coord (z i) j)| :=
      Finset.single_le_sum (f := fun j => |ex (coord (z i) j)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h3 := le_abs_self (ex (coord (z i) j))
    refine ((bd_ex _).mul (bd_ex _)).mono ?_
    rw [ex_inv, hdv]; omega
  choose t ht using fun j : Fin 4 =>
    exists_int_approx Z.S (fun i => (emb i.1 d)⁻¹ * coord (z i) j) (fun i => hint i j)
      fun i => n i - B i - ex (emb i.1 d)
  let w : Z.D := ofCoord fun j => (t j : Z.k)
  refine ⟨d • w, ?_, fun i => ?_⟩
  · have hw : c • w ∈ Z.O := hrO ⟨w, fun j => ⟨t j, by simp [w]⟩, rfl⟩
    rw [hd, div_eq_inv_mul, mul_smul]
    exact inOS_inv_smul hs (inOS_of_mem hw)
  · have e : rho Z i (d • w) - A i = (spl Z i).toLinearMap (Z.loc i.1 (d • w) - z i) := by
      rw [map_sub]; congr 1; exact ((spl Z i).apply_symm_apply _).symm
    rw [e]
    refine (hB i (n i - B i) _ fun j => ?_).mono (by omega)
    have e2 : coord (Z.loc i.1 (d • w) - z i) j =
        emb i.1 d * (emb i.1 (t j : Z.k) - (emb i.1 d)⁻¹ * coord (z i) j) := by
      rw [coord_sub, mul_sub, mul_inv_cancel_left₀ (hde i)]
      simp only [Alg.loc, coord_qmap, coord_smul, w, coord_ofCoord, map_mul]
    rw [e2]
    exact ((bd_ex _).mul (ht j i)).mono (by omega)

variable (Z) in
theorem dense : (sys Z).Dense where
  approx := exists_approx Z
  scalar m := by
    obtain ⟨y, hy, hm⟩ := exists_int_ordv Z.S m
    exact ⟨y, coe_ne hy, inOS_of_mem (alg_mem Z.isOrder y), fun i => by rw [ordF_eq, hm]⟩
  unit _ h := Algebra.isUnit_iff_nrd.2 h

end

end QuaternionKernel.Trees
