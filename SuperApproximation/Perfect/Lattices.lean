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

public import SuperApproximation.Adjoint.Open
public import SuperApproximation.Setup.Base
public import SuperApproximation.Perfect.Radical

/-!
# Lattices in the `p`-adic span of a rational space of matrices

Coordinates with respect to a finite spanning family, and approximation of the integral
points of one space by a lattice modulo another space.
-/

@[expose] public section

set_option linter.all false

open Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br)
open Calculus.Ad

namespace ModelSetup.PO

noncomputable section

variable {d : ℕ}

/-! ### Projections and coordinates -/

/-- A projection onto `W`. -/
def pj (W : Submodule ℚ (QMat d)) : QMat d →ₗ[ℚ] QMat d := (exists_proj W).choose

theorem pj_mem (W : Submodule ℚ (QMat d)) (x : QMat d) : pj W x ∈ W :=
  (exists_proj W).choose_spec.1 x

theorem pj_fix {W : Submodule ℚ (QMat d)} {x : QMat d} (h : x ∈ W) : pj W x = x :=
  (exists_proj W).choose_spec.2 x h

/-- A finite family in `S` spanning `W`, with linear coordinates. -/
structure Co (S : Set (QMat d)) (W : Submodule ℚ (QMat d)) where
  n : ℕ
  v : Fin n → QMat d
  mem : ∀ k, v k ∈ S
  co : QMat d →ₗ[ℚ] QVec n
  recon : ∀ x ∈ W, ext v (co x) = x

theorem nonempty_co {S : Set (QMat d)} {W : Submodule ℚ (QMat d)}
    (h : W ≤ Submodule.span ℚ S) : Nonempty (Co S W) := by
  classical
  obtain ⟨T, hT, hTW⟩ := Submodule.fg_span_iff_fg_span_finset_subset S |>.1
    (IsNoetherian.noetherian (Submodule.span ℚ S))
  let v : Fin T.card → QMat d := fun k => (T.equivFin.symm k).1
  have hv : ∀ k, v k ∈ S := fun k => hT (T.equivFin.symm k).2
  have hle : W ≤ LinearMap.range (ext v) := by
    refine (h.trans hTW.le).trans (Submodule.span_le.2 fun x hx => ?_)
    refine ⟨Pi.single (T.equivFin ⟨x, hx⟩) 1, ?_⟩
    rw [ext_eb]; simp [v]
  obtain ⟨s, hs⟩ := (ext v).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨⟨T.card, v, hv, s ∘ₗ (LinearMap.codRestrict _ (pj W) fun x => hle (pj_mem W x)),
    fun x hx => ?_⟩⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs ⟨pj W x, hle (pj_mem W x)⟩)
  exact this.trans (pj_fix hx)

/-- Brackets of elements of `A` and `B`. -/
def brs (A B : Submodule ℚ (QMat d)) : Set (QMat d) := {z | ∃ a ∈ A, ∃ b ∈ B, z = bq a b}

theorem bS_le_span (A B : Submodule ℚ (QMat d)) : bS A B ≤ Submodule.span ℚ (brs A B) :=
  bS_le fun a ha b hb => Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Coordinates in terms of brackets. -/
structure CoB (A B W : Submodule ℚ (QMat d)) where
  C : Co (brs A B) W
  a : Fin C.n → QMat d
  b : Fin C.n → QMat d
  ha : ∀ k, a k ∈ A
  hb : ∀ k, b k ∈ B
  eq : ∀ k, C.v k = bq (a k) (b k)

theorem nonempty_coB {A B W : Submodule ℚ (QMat d)} (h : W ≤ bS A B) : Nonempty (CoB A B W) := by
  obtain ⟨C⟩ := nonempty_co (h.trans (bS_le_span A B))
  have : ∀ k, ∃ a ∈ A, ∃ b ∈ B, C.v k = bq a b := C.mem
  choose a ha b hb e using this
  exact ⟨⟨C, a, b, ha, hb, e⟩⟩

/-! ### Over `ℚ_p` -/

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The `p`-adic span. -/
abbrev sp (W : Submodule ℚ (QMat d)) : Submodule ℚ_[p] (PMat p d) := spanP (W : Set (QMat d))

theorem tp_sp {W : Submodule ℚ (QMat d)} {x : QMat d} (h : x ∈ W) : tp p x ∈ sp p W :=
  tp_mem_spanP h

theorem sp_mono {W W' : Submodule ℚ (QMat d)} (h : W ≤ W') : sp p W ≤ sp p W' :=
  spanP_le fun _ hx => tp_sp (h hx)

theorem eq_zero_of_sp_bot {x : PMat p d} (h : x ∈ sp p (⊥ : Submodule ℚ (QMat d))) : x = 0 :=
  (Submodule.mem_bot _).1 (spanP_le (T := ⊥) (fun y hy => by
    rw [(Submodule.mem_bot ℚ).1 hy, map_zero]; exact zero_mem _) h)

theorem mmQ_mem {E : ℕ} {f : QMat d →ₗ[ℚ] QMat E} {W : Submodule ℚ (QMat E)}
    (h : ∀ x, f x ∈ W) (x : PMat p d) : mmQ f x ∈ sp p W :=
  mem_of_tp (S := (sp p W).comap (mmQ f)) (fun y => by
    rw [Submodule.mem_comap, mmQ_tp]; exact tp_sp (h y)) x

theorem vmQ_mem {D : ℕ} {f : QVec D →ₗ[ℚ] QMat d} {W : Submodule ℚ (QMat d)}
    (h : ∀ x, f x ∈ W) (x : PVec p D) : vmQ f x ∈ sp p W :=
  mem_of_vp (S := (sp p W).comap (vmQ f)) (fun y => by
    rw [Submodule.mem_comap, vmQ_vp]; exact tp_sp (h y)) x

/-- Two maps agreeing on `W` agree on its span. -/
theorem sp_eq {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] {W : Submodule ℚ (QMat d)}
    (f g : PMat p d →ₗ[ℚ_[p]] V) (h : ∀ x ∈ W, f (tp p x) = g (tp p x)) {x : PMat p d}
    (hx : x ∈ sp p W) : f x = g x :=
  spanP_le (T := LinearMap.eqLocus f g) h hx

theorem pjP_fix {W : Submodule ℚ (QMat d)} {x : PMat p d} (hx : x ∈ sp p W) :
    mmQ (pj W) x = x :=
  sp_eq (mmQ (pj W)) LinearMap.id (fun y hy => by rw [mmQ_tp, pj_fix hy]; rfl) hx

theorem mem_sp_iff {W : Submodule ℚ (QMat d)} {x : PMat p d} : x ∈ sp p W ↔ mmQ (pj W) x = x :=
  ⟨pjP_fix, fun h => h ▸ mmQ_mem (pj_mem W) x⟩

theorem tp_bq (x y : QMat d) : tp p (bq x y) = br (tp p x) (tp p y) := by
  rw [map_sub, map_mul, map_mul]; rfl

theorem br_sp {A B W : Submodule ℚ (QMat d)} (h : ∀ a ∈ A, ∀ b ∈ B, bq a b ∈ W)
    {x y : PMat p d} (hx : x ∈ sp p A) (hy : y ∈ sp p B) : br x y ∈ sp p W :=
  bilin_mem_spanP (brB ℚ_[p] d) (R := sp p W) (fun a ha b hb => by
    change br _ _ ∈ _; rw [← tp_bq]; exact tp_sp (h a ha b hb)) hx hy

/-- Conjugation over `ℚ_p`. -/
def adp (g : GL (Fin d) ℚ) (x : PMat p d) : PMat p d :=
  tp p (g : QMat d) * x * tp p ((g⁻¹ : GL (Fin d) ℚ) : QMat d)

theorem tp_AdQ (g : GL (Fin d) ℚ) (x : QMat d) : tp p (AdQ g x) = adp g (tp p x) := by
  simp only [AdQ, adp, map_mul]

theorem mmQ_cj (g : GL (Fin d) ℚ) (x : PMat p d) : mmQ (cj g) x = adp g x :=
  mat_ind (mmQ (cj g)) (LinearMap.mulRight ℚ_[p] (tp p ((g⁻¹ : GL (Fin d) ℚ) : QMat d)) ∘ₗ
    LinearMap.mulLeft ℚ_[p] (tp p (g : QMat d))) (fun y => by rw [mmQ_tp]; exact tp_AdQ g y) x

theorem adp_sp {W : Submodule ℚ (QMat d)} {g : GL (Fin d) ℚ} (h : ∀ x ∈ W, AdQ g x ∈ W)
    {x : PMat p d} (hx : x ∈ sp p W) : adp g x ∈ sp p W := by
  rw [← mmQ_cj]
  exact spanP_le (T := (sp p W).comap (mmQ (cj g))) (fun y hy => by
    rw [Submodule.mem_comap, mmQ_tp]; exact tp_sp (h y hy)) hx

theorem vmQ_ext {n : ℕ} (v : Fin n → QMat d) (e : PVec p n) :
    vmQ (ext v) e = ∑ k, e k • tp p (v k) := by
  change ∑ k, e k • tp p (ext v (Pi.single k 1)) = _
  simp only [ext_eb]

theorem Co.reconP {S : Set (QMat d)} {W : Submodule ℚ (QMat d)} (C : Co S W) {x : PMat p d}
    (hx : x ∈ sp p W) : ∑ k, mvQ C.co x k • tp p (C.v k) = x := by
  rw [← vmQ_ext]
  exact sp_eq (vmQ (ext C.v) ∘ₗ mvQ C.co) LinearMap.id (fun y hy => by
    simp [C.recon y hy]) hx

/-! ### Scaling -/

/-- Multiplication by `p^c`. -/
def pw (c : ℕ) (x : PMat p d) : PMat p d := (p : ℚ_[p]) ^ c • x

theorem pw_pw (c c' : ℕ) (x : PMat p d) : pw c (pw c' x) = pw (c + c') x := by
  rw [pw, pw, pw, smul_smul, pow_add]
theorem pw_add (c : ℕ) (x y : PMat p d) : pw c (x + y) = pw c x + pw c y := smul_add _ _ _
theorem pw_sub (c : ℕ) (x y : PMat p d) : pw c (x - y) = pw c x - pw c y := smul_sub _ _ _
theorem pw_neg (c : ℕ) (x : PMat p d) : pw c (-x) = -pw c x := smul_neg _ _
theorem pw_zero (c : ℕ) : pw c (0 : PMat p d) = 0 := smul_zero _
theorem pw_sum {ι : Type*} (c : ℕ) (s : Finset ι) (f : ι → PMat p d) :
    pw c (∑ i ∈ s, f i) = ∑ i ∈ s, pw c (f i) := smul_sum
theorem pw_smul (c : ℕ) (r : ℚ_[p]) (x : PMat p d) : pw c (r • x) = ((p : ℚ_[p]) ^ c * r) • x :=
  smul_smul _ _ _
theorem br_pw (c c' : ℕ) (x y : PMat p d) : br (pw c x) (pw c' y) = pw (c + c') (br x y) := by
  rw [← pw_pw, pw, Calculus.br_smul_left, pw, Calculus.br_smul_right]; rfl
theorem pw_mem {V : Submodule ℚ_[p] (PMat p d)} (c : ℕ) {x : PMat p d} (h : x ∈ V) : pw c x ∈ V :=
  V.smul_mem _ h
theorem pw_amem {A : AddSubgroup (PMat p d)} (c : ℕ) {x : PMat p d} (h : x ∈ A) : pw c x ∈ A := by
  rw [pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact nsmul_mem h _
theorem dp_pw (c : ℕ) {i : ℤ} {x : PMat p d} (h : Dp i x) : Dp (c + i) (pw c x) := dp_pow_smul c h
theorem dp_pw0 (c : ℕ) {x : PMat p d} (h : Dp 0 x) : Dp 0 (pw c x) := (dp_pw c h).mono (by omega)
theorem ds_pw {c : ℕ} {r : ℚ_[p]} (h : Ds (-c) r) : Ds 0 ((p : ℚ_[p]) ^ c * r) :=
  ((ds_pow c).mul h).mono (by omega)
theorem dp_pw_of {c : ℕ} {x : PMat p d} (h : Dp (-c) x) : Dp 0 (pw c x) :=
  (dp_pw c h).mono (by omega)

/-! ### Lattices -/

/-- `A` consists of integral points of `V` and is stable under `ℤ_p`. -/
structure Cl (V : Submodule ℚ_[p] (PMat p d)) (A : AddSubgroup (PMat p d)) : Prop where
  mem : ∀ x ∈ A, x ∈ V
  int : ∀ x ∈ A, Dp 0 x
  smul : ∀ r : ℚ_[p], Ds 0 r → ∀ x ∈ A, r • x ∈ A

/-- A graded family of lattices in the Lie algebra of `Γ`. -/
structure Lat (Γ : Subgroup (GL (Fin d) ℚ)) (p : ℕ) [Fact p.Prime] where
  A : ℕ → AddSubgroup (PMat p d)
  cl : ∀ w, Cl (sp p (lieQ Γ)) (A w)
  mono : ∀ i j, i ≤ j → A i ≤ A j
  ad : ∀ w, ∀ g ∈ Γ, ∀ x ∈ A w, adp g x ∈ A w
  brk : ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, br x y ∈ A (i + j + 1)

/-- `A` approximates `p^c` times the integral points of `W` modulo `F`. -/
def Near (A : AddSubgroup (PMat p d)) (c : ℕ) (W F : Submodule ℚ (QMat d)) : Prop :=
  ∀ x ∈ sp p W, Dp 0 x → ∃ y ∈ A, y - pw c x ∈ sp p F

variable {V : Submodule ℚ_[p] (PMat p d)} {A A' B : AddSubgroup (PMat p d)}
  {W F F' : Submodule ℚ (QMat d)} {c c' : ℕ}

theorem Near.mono (h : Near A c W F) (hA : A ≤ B) (hc : c ≤ c') : Near B c' W F := fun x hx h0 => by
  obtain ⟨y, hy, e⟩ := h x hx h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  exact ⟨pw k y, pw_amem k (hA hy), by rw [← pw_pw, ← pw_sub]; exact pw_mem k e⟩

theorem Near.trans (h : Near A c W F) (h' : Near A c' F F') (hA : ∀ y ∈ A, Dp 0 y) :
    Near A (c' + c) W F' := fun x hx h0 => by
  obtain ⟨y, hy, e⟩ := h x hx h0
  obtain ⟨z, hz, e'⟩ := h' _ e ((hA y hy).sub (dp_pw0 c h0))
  refine ⟨pw c' y - z, sub_mem (pw_amem _ hy) hz, ?_⟩
  rw [← pw_pw]
  convert neg_mem e' using 1
  rw [pw_sub]; abel

theorem Near.exact (h : Near A c W ⊥) {x : PMat p d} (hx : x ∈ sp p W) (h0 : Dp 0 x) :
    pw c x ∈ A := by
  obtain ⟨y, hy, e⟩ := h x hx h0
  rwa [← sub_eq_zero.1 (eq_zero_of_sp_bot e)]

/-- Approximation of a fixed rational element. -/
theorem Near.fix (h : Near A c W F) {k : ℕ} {v : QMat d} (hv : v ∈ W) (hk : Dp (-k) (tp p v)) :
    ∃ y ∈ A, y - pw (c + k) (tp p v) ∈ sp p F := by
  rw [← pw_pw]; exact h _ (pw_mem k (tp_sp hv)) (dp_pw_of hk)

/-- The coordinates of `C` lose at most `k` digits. -/
def Co.Ok {S : Set (QMat d)} (C : Co S W) (k p : ℕ) [Fact p.Prime] : Prop :=
  ∀ x : PMat p d, Dp 0 x → Dv (-k) (mvQ C.co x)

theorem Co.unif {S : Set (QMat d)} (C : Co S W) : Unif fun k p _ => C.Ok k p :=
  (bnd_mvQ C.co).unif.imp fun k p _ h x hx => by simpa using h 0 x hx

theorem Co.near {S : Set (QMat d)} (C : Co S W) {k : ℕ} (hk : C.Ok k p) (hA : Cl V A)
    (h : ∀ j, ∃ y ∈ A, y - pw c (tp p (C.v j)) ∈ sp p F) : Near A (k + c) W F := fun x hx h0 => by
  choose y hy e using h
  refine ⟨∑ j, ((p : ℚ_[p]) ^ k * mvQ C.co x j) • y j,
    sum_mem fun j _ => hA.smul _ (ds_pw (hk x h0 j)) _ (hy j), ?_⟩
  have : ∑ j, ((p : ℚ_[p]) ^ k * mvQ C.co x j) • y j - pw (k + c) x =
      ∑ j, ((p : ℚ_[p]) ^ k * mvQ C.co x j) • (y j - pw c (tp p (C.v j))) := by
    rw [show pw (k + c) x = pw (k + c) (∑ k, mvQ C.co x k • tp p (C.v k)) by rw [C.reconP hx]]
    simp only [smul_sub, sum_sub_distrib, pw_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold pw; rw [smul_smul, smul_smul, pow_add]; congr 1; ring
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (e j)

/-- Brackets of approximations. -/
theorem CoB.unif {A₁ A₂ : Submodule ℚ (QMat d)} (C : CoB A₁ A₂ W) :
    Unif fun k p _ => ∀ (V : Submodule ℚ_[p] (PMat p d)) (A A' B : AddSubgroup (PMat p d))
      (F₁ F₂ F : Submodule ℚ (QMat d)) (c c' : ℕ), Cl V B →
      (∀ x ∈ A, ∀ y ∈ A', br x y ∈ B) → Near A c A₁ F₁ → Near A' c' A₂ F₂ →
      (∀ a ∈ F₁, ∀ b ∈ A₂, bq a b ∈ F) → (∀ a ∈ A₁, ∀ b ∈ F₂, bq a b ∈ F) →
      (∀ a ∈ F₁, ∀ b ∈ F₂, bq a b ∈ F) → Near B (k + (c + c')) W F := by
  refine (Unif.scale (C.C.unif.and (Unif.all fun j => (unif_mat (C.a j)).and (unif_mat (C.b j))))
    3 0 fun k k' p _ hk' ⟨hC, hab⟩ V A A' B F₁ F₂ F c c' hB hbr h1 h2 f1 f2 f3 => ?_)
  have := C.C.near (c := (c + k) + (c' + k)) (F := F) hC hB fun j => by
    obtain ⟨y, hy, e⟩ := h1.fix (C.ha j) (hab j).1
    obtain ⟨z, hz, e'⟩ := h2.fix (C.hb j) (hab j).2
    refine ⟨br y z, hbr y hy z hz, ?_⟩
    rw [C.eq, tp_bq, ← br_pw]
    set u := pw (c + k) (tp p (C.a j))
    set v := pw (c' + k) (tp p (C.b j))
    have hu : u ∈ sp p A₁ := pw_mem _ (tp_sp (C.ha j))
    have hv : v ∈ sp p A₂ := pw_mem _ (tp_sp (C.hb j))
    have : br y z - br u v = br (y - u) v + br u (z - v) + br (y - u) (z - v) := by
      simp only [Calculus.br_sub_left, Calculus.br_sub_right]; abel
    rw [this]
    exact add_mem (add_mem (br_sp f1 e hv) (br_sp f2 hu e')) (br_sp f3 e e')
  rw [show k + ((c + k) + (c' + k)) = 3 * k + (c + c') by ring] at this
  exact this.mono le_rfl (by omega)

end

end ModelSetup.PO
