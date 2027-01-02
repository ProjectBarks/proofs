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

public import SuperApproximation.Perfect.Lattices

/-!
# Filling the radical

A graded family of lattices in a perfect Lie algebra that contains lifts of a basis of the
semisimple quotient contains, at some fixed weight and with a loss independent of `p`, all
integral points of the algebra.
-/

@[expose] public section

set_option linter.all false

open Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br)
open Calculus.Ad
open ModelSetup.PO.RadSys (Term evC GoodC IsLift)

namespace ModelSetup.PO

noncomputable section

variable {d D : ℕ}

/-! ### Certificates as operators -/

/-- The action of one term of a certificate on the `i`-th lift. -/
def opT (t : Term d D) (i : Fin D) : QMat d →ₗ[ℚ] QMat d :=
  t.1 • ((if t.2.2.1 = i then cj t.2.1 - 1 else 0) - t.2.2.2 i • LinearMap.id)

/-- The action of a certificate on the `i`-th lift. -/
def opC (c : List (Term d D)) (i : Fin D) : QMat d →ₗ[ℚ] QMat d := (c.map fun t => opT t i).sum

theorem sum_opT (t : Term d D) (X : Fin D → QMat d) :
    ∑ i, opT t i (X i) = t.1 • (AdQ t.2.1 (X t.2.2.1) - X t.2.2.1 - ext X t.2.2.2) := by
  have : ∀ i, opT t i (X i) =
      t.1 • ((if t.2.2.1 = i then AdQ t.2.1 (X i) - X i else 0) - t.2.2.2 i • X i) := fun i => by
    unfold opT; split_ifs <;> rfl
  simp only [this, ← smul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ext_apply]

theorem evC_eq (c : List (Term d D)) (X : Fin D → QMat d) : evC c X = ∑ i, opC c i (X i) := by
  induction c with
  | nil => simp [evC, opC]
  | cons t c ih =>
    simp only [opC, List.map_cons, List.sum_cons, LinearMap.add_apply, sum_add_distrib] at ih ⊢
    rw [← ih, sum_opT]; simp [evC]

variable {p : ℕ} [hp : Fact p.Prime]

/-- The value of a certificate over `ℚ_p`. -/
def evCP (c : List (Term d D)) (X : Fin D → PMat p d) : PMat p d := ∑ i, mmQ (opC c i) (X i)

theorem mmQ_add (f g : QMat d →ₗ[ℚ] QMat d) (x : PMat p d) :
    mmQ (f + g) x = mmQ f x + mmQ g x :=
  mat_ind (p := p) (mmQ (f + g)) (mmQ f + mmQ g) (fun y => by simp) x

theorem opT_pos {t : Term d D} {i : Fin D} (h : t.2.2.1 = i) (y : QMat d) :
    opT t i y = t.1 • (cj t.2.1 y - y) - (t.1 * t.2.2.2 i) • y := by
  simp only [opT, h, if_true, smul_sub, smul_smul]; rfl

theorem opT_neg {t : Term d D} {i : Fin D} (h : ¬ t.2.2.1 = i) (y : QMat d) :
    opT t i y = 0 - (t.1 * t.2.2.2 i) • y := by
  simp only [opT, h, if_false, smul_sub, smul_smul, smul_zero]; rfl

theorem mmQ_opT (t : Term d D) (X : Fin D → PMat p d) :
    ∑ i, mmQ (opT t i) (X i) = (t.1 : ℚ_[p]) • (adp t.2.1 (X t.2.2.1) - X t.2.2.1) -
      ∑ i, ((t.1 * t.2.2.2 i : ℚ) : ℚ_[p]) • X i := by
  have : ∀ i, mmQ (opT t i) (X i) = (if t.2.2.1 = i then
      (t.1 : ℚ_[p]) • (adp t.2.1 (X i) - X i) else 0) - ((t.1 * t.2.2.2 i : ℚ) : ℚ_[p]) • X i :=
    fun i => by
    rw [← mmQ_cj]
    split_ifs with h
    · exact mat_ind (p := p) (mmQ (opT t i)) ((t.1 : ℚ_[p]) • (mmQ (cj t.2.1) - LinearMap.id) -
        ((t.1 * t.2.2.2 i : ℚ) : ℚ_[p]) • LinearMap.id) (fun y => by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, mmQ_tp, LinearMap.id_apply,
            opT_pos h, tp_smul, map_sub]) _
    · exact mat_ind (p := p) (mmQ (opT t i)) (0 - ((t.1 * t.2.2.2 i : ℚ) : ℚ_[p]) • LinearMap.id)
        (fun y => by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, mmQ_tp, LinearMap.id_apply,
            LinearMap.zero_apply, opT_neg h, tp_smul, map_sub, map_zero]) (X i)
  simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

theorem evCP_cons (t : Term d D) (c : List (Term d D)) (X : Fin D → PMat p d) :
    evCP (t :: c) X = ∑ i, mmQ (opT t i) (X i) + evCP c X := by
  rw [evCP, evCP, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => mmQ_add _ _ _

theorem evCP_nil (X : Fin D → PMat p d) : evCP [] X = 0 :=
  sum_eq_zero fun i _ => mat_ind (p := p) (mmQ (opC [] i)) 0 (fun y => by simp [opC]) _

variable {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}

/-- A fixed multiple of the value of a certificate lies in the lattice. -/
theorem unif_evCP {c : List (Term d 𝔤.D)} (hc : GoodC Γ π c) :
    Unif fun k p _ => ∀ (L : Lat Γ p) (w : ℕ) (X : Fin 𝔤.D → PMat p d), (∀ i, X i ∈ L.A w) →
      pw k (evCP c X) ∈ L.A w := by
  induction c with
  | nil => exact ⟨0, fun k _ p _ L w X _ => by rw [evCP_nil, pw_zero]; exact zero_mem _⟩
  | cons t c ih =>
    have ht := (hc t List.mem_cons_self).1
    refine ((ih fun u hu => hc u (List.mem_cons_of_mem _ hu)).and ((unif_rat t.1).and
      (Unif.all fun i => unif_rat (t.1 * t.2.2.2 i)))).imp fun k p _ ⟨h, h1, h2⟩ L w X hX => ?_
    rw [evCP_cons, pw_add, mmQ_opT, pw_sub, pw_smul, pw_sum]
    refine add_mem (sub_mem ((L.cl w).smul _ (ds_pw h1) _
      (sub_mem (L.ad w _ ht _ (hX _)) (hX _))) (sum_mem fun i _ => ?_)) (h L w X hX)
    rw [pw_smul]; exact (L.cl w).smul _ (ds_pw (h2 i)) _ (hX i)

variable (π) in
/-- `A` contains lifts of `p^l` times the standard basis. -/
def Lifts (A : AddSubgroup (PMat p d)) (l : ℕ) : Prop :=
  ∀ i, ∃ x ∈ A, mvQ π x = (p : ℚ_[p]) ^ l • Pi.single i 1

/-! ### The radical over `ℚ_p` -/

namespace RadSys
variable (S : RadSys Γ 𝔤 π)
include S

/-- A projection onto the radical. -/
def rp : QMat d →ₗ[ℚ] QMat d := pj (lieQ Γ) - S.σ ∘ₗ π ∘ₗ pj (lieQ Γ)

theorem rp_mem (x : QMat d) : S.rp x ∈ rad Γ π := S.sub_σ_mem (pj_mem _ x)

theorem mvQ_vmQ (e : PVec p 𝔤.D) : mvQ π (vmQ S.σ e) = e :=
  vec_ind (mvQ π ∘ₗ vmQ S.σ) LinearMap.id (fun y => by simp) e

theorem sub_mem_sp {x : PMat p d} (hx : x ∈ sp p (lieQ Γ)) :
    x - vmQ S.σ (mvQ π x) ∈ sp p (rad Γ π) := by
  have : x - vmQ S.σ (mvQ π x) = mmQ S.rp x :=
    sp_eq (LinearMap.id - vmQ S.σ ∘ₗ mvQ π) (mmQ S.rp) (fun y hy => by
      simp [rp, pj_fix hy]) hx
  rw [this]; exact mmQ_mem S.rp_mem x

theorem mem_sp_rad {x : PMat p d} (hx : x ∈ sp p (lieQ Γ)) (h0 : mvQ π x = 0) :
    x ∈ sp p (rad Γ π) := by simpa [h0] using S.sub_mem_sp hx


/-- The certificate identity over `ℚ_p`. -/
theorem evCP_sub {v : QMat d} {c : List (Term d 𝔤.D)}
    (hc : ∀ X, IsLift (Γ := Γ) (π := π) X → evC c X - v ∈ lc (rad Γ π) 1) (l : ℕ)
    {X : Fin 𝔤.D → PMat p d} (hX : ∀ i, X i ∈ sp p (lieQ Γ))
    (hπ : ∀ i, mvQ π (X i) = (p : ℚ_[p]) ^ l • Pi.single i 1) :
    evCP c X - pw l (tp p v) ∈ sp p (lc (rad Γ π) 1) := by
  set F := lc (rad Γ π) 1
  let X₀ : Fin 𝔤.D → QMat d := fun i => S.σ (Pi.single i 1)
  have h₀ : IsLift (Γ := Γ) (π := π) X₀ := fun i => ⟨S.σ_mem _, S.π_σ _⟩
  have base := hc X₀ h₀
  have hop : ∀ i, ∀ r ∈ rad Γ π, opC c i r ∈ F := fun i r hr => by
    have := hc (fun j => X₀ j + if j = i then r else 0) fun j => by
      dsimp only
      split_ifs
      · exact ⟨add_mem (h₀ j).1 (mem_rad.1 hr).1, by rw [map_add, (mem_rad.1 hr).2, add_zero, (h₀ j).2]⟩
      · simpa using h₀ j
    have e : evC c (fun j => X₀ j + if j = i then r else 0) = evC c X₀ + opC c i r := by
      simp only [evC_eq, map_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [e] at this
    convert sub_mem this base using 1; abel
  have h1 : ∑ i, mmQ (opC c i) (pw l (tp p (X₀ i))) - pw l (tp p v) ∈ sp p F := by
    rw [evC_eq] at base
    have := pw_mem l (tp_sp (p := p) base)
    rw [map_sub, map_sum, pw_sub, pw_sum] at this
    simpa only [pw, map_smul, mmQ_tp] using this
  have h2 : ∀ i, mmQ (opC c i) (X i - pw l (tp p (X₀ i))) ∈ sp p F := fun i => by
    refine spanP_le (T := (sp p F).comap (mmQ (opC c i))) (fun y hy => ?_)
      (S.mem_sp_rad (sub_mem (hX i) (pw_mem l (tp_sp (h₀ i).1))) ?_)
    · rw [Submodule.mem_comap, mmQ_tp]; exact tp_sp (hop i y hy)
    · rw [map_sub, hπ, pw, map_smul, mvQ_tp, (h₀ i).2, vp_single, sub_self]
  convert add_mem h1 (sum_mem (t := univ) fun i _ => h2 i) using 1
  simp only [evCP, map_sub, sum_sub_distrib]; abel

/-- The first layer of the radical. -/
theorem exists_first (l : ℕ) : ∃ c, ∀ (p : ℕ) [Fact p.Prime] (L : Lat Γ p),
    Lifts π (L.A 0) l → Near (L.A 0) c (rad Γ π) (lc (rad Γ π) 1) := by
  obtain ⟨C⟩ := nonempty_co (S := (rad Γ π : Set (QMat d))) (W := rad Γ π) Submodule.subset_span
  choose cert hg hc using fun j => S.exists_cert (C.mem j)
  obtain ⟨k, hk⟩ := (C.unif.and (Unif.all fun j => unif_evCP (hg j))).get
  refine ⟨k + (k + l), fun p _ L hL => ?_⟩
  choose X hX hπ using hL
  refine C.near (hk p).1 (L.cl 0) fun j => ⟨_, (hk p).2 j L 0 X hX, ?_⟩
  rw [← pw_pw, ← pw_sub]
  exact pw_mem k (S.evCP_sub (hc j) l (fun i => (L.cl 0).mem _ (hX i)) hπ)

/-- The `k`-th layer of the radical. -/
theorem exists_layer (l k : ℕ) : ∃ w c, ∀ (p : ℕ) [Fact p.Prime] (L : Lat Γ p),
    Lifts π (L.A 0) l → Near (L.A w) c (lc (rad Γ π) k) (lc (rad Γ π) (k + 1)) := by
  obtain ⟨c₀, h₀⟩ := S.exists_first l
  induction k with
  | zero => exact ⟨0, c₀, h₀⟩
  | succ k ih =>
    obtain ⟨w, c, h⟩ := ih
    obtain ⟨C⟩ := nonempty_coB (A := lc (rad Γ π) k) (B := rad Γ π)
      (W := lc (rad Γ π) (k + 1)) le_rfl
    obtain ⟨m, hm⟩ := C.unif.get
    exact ⟨w + 0 + 1, m + (c + c₀), fun p _ L hL => hm p _ _ _ _ _ _ _ c c₀ (L.cl _)
      (L.brk w 0) (h p L hL) (h₀ p L hL) (fun a ha b hb => mem_bS ha hb)
      (fun a ha b hb => bq_mem_lc2 ha hb)
      (fun a ha b hb => lc_succ_le S.bS_rad_le _ (bq_mem_lc2 ha hb))⟩

/-- Lifts of the quotient approximate the whole algebra modulo the radical. -/
theorem exists_top (l : ℕ) : ∃ c, ∀ (p : ℕ) [Fact p.Prime] (L : Lat Γ p),
    Lifts π (L.A 0) l → Near (L.A 0) c (lieQ Γ) (rad Γ π) := by
  obtain ⟨k, hk⟩ := (bnd_mvQ π).unif.get
  refine ⟨k + l, fun p _ L hL x hx h0 => ?_⟩
  choose X hX hπ using hL
  have hd : Dv (-k) (mvQ π x) := by simpa using hk p 0 x h0
  set y := ∑ i, ((p : ℚ_[p]) ^ k * mvQ π x i) • X i
  have hy : y ∈ L.A 0 := sum_mem fun i _ => (L.cl 0).smul _ (ds_pw (hd i)) _ (hX i)
  refine ⟨y, hy, S.mem_sp_rad (sub_mem ((L.cl 0).mem _ hy) (pw_mem _ hx)) ?_⟩
  rw [map_sub, sub_eq_zero, pw, map_smul]
  conv_rhs => rw [vec_eq_sum (mvQ π x)]
  simp only [y, map_sum, map_smul, hπ, smul_sum, smul_smul, pow_add]
  exact sum_congr rfl fun i _ => by congr 1; ring

/-- Some weight of the family fills the whole algebra. -/
theorem exists_fill (l : ℕ) : ∃ w c, ∀ (p : ℕ) [Fact p.Prime] (L : Lat Γ p),
    Lifts π (L.A 0) l → Near (L.A w) c (lieQ Γ) ⊥ := by
  have key : ∀ k, ∃ w c, ∀ (p : ℕ) [Fact p.Prime] (L : Lat Γ p),
      Lifts π (L.A 0) l → Near (L.A w) c (lieQ Γ) (lc (rad Γ π) k) := fun k => by
    induction k with
    | zero => obtain ⟨c, h⟩ := S.exists_top l; exact ⟨0, c, h⟩
    | succ k ih =>
      obtain ⟨w, c, h⟩ := ih
      obtain ⟨w', c', h'⟩ := S.exists_layer l k
      exact ⟨w + w', c' + c, fun p _ L hL =>
        ((h p L hL).mono (L.mono w (w + w') (by omega)) le_rfl).trans
          ((h' p L hL).mono (L.mono w' (w + w') (by omega)) le_rfl) (L.cl _).int⟩
  obtain ⟨r, hr⟩ := S.exists_lc_bot
  simpa only [hr] using key r

end RadSys

/-- Brackets of a lattice filling a perfect algebra fill it again. -/
theorem exists_fill_br {W : Submodule ℚ (QMat d)} (hW : W ≤ bS W W) (c : ℕ) :
    ∃ c', ∀ (p : ℕ) [Fact p.Prime] (V : Submodule ℚ_[p] (PMat p d)) (A A' B : AddSubgroup _),
      Cl V B → (∀ x ∈ A, ∀ y ∈ A', br x y ∈ B) → Near A c W ⊥ → Near A' c W ⊥ → Near B c' W ⊥ := by
  obtain ⟨C⟩ := nonempty_coB hW
  obtain ⟨m, hm⟩ := C.unif.get
  have z : ∀ a ∈ (⊥ : Submodule ℚ (QMat d)), ∀ b : QMat d, bq a b ∈ (⊥ : Submodule ℚ (QMat d)) :=
    fun a ha b => by rw [(Submodule.mem_bot ℚ).1 ha]; simp [bq]
  exact ⟨m + (c + c), fun p _ V A A' B hB hbr h h' => hm p V A A' B ⊥ ⊥ ⊥ c c hB hbr h h'
    (fun a ha b _ => z a ha b) (fun a _ b hb => by rw [bq_skew]; exact neg_mem (z b hb a))
    (fun a ha b _ => z a ha b)⟩

end

end ModelSetup.PO
