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

public import ThinPart.Shared.Tor.RealC

@[expose] public section

set_option linter.all false

/-!
# Geometry of the torus packet

Separated pairs `(δ i, u i)` of a coroot divisor and a vector of logarithms give points
`y i = g i * t (u i) * x` of `G`, where `g i` realizes `δ i` and `t (u i)` shifts along the
archimedean torus. Few translates `d * y i'` with `d ∈ Δ` come within distance `2` of one
`y i`: modulo the torus, `g i⁻¹ d g i'` is determined by traces of products of conjugates of
`γ`, and inside one coset of the torus the index `i'` is unique and `d` is determined by
bounded algebraic integers.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.TG

open Module Finset Matrix Real NumberField ThinPart Shared Shared.Tor Shared.Torus
open LieArith (GTor RSys monoM cju cju_mul cju_one cju_mul_left cju_cju_inv repLat mem_repLat
  repLat_mul_mem one_mem_repLat intLat_repLat overK real_overK overK_mem normK toInt coe_toInt
  small_of_emb card_of_code_le cntExp preserves_one preserves_mul preserves_inv)
open OrbitGeom (displ displ_mul_le displ_conj displ_le_add dst_tri dst_symm dst_left evalW
  evalW_append trProf trProf_nonneg sum_trProf_le cntE Compl)

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ### Realized automorphisms -/

variable (P) in
/-- The group of automorphisms over `k` together with their realizations in `G`. -/
def rg : Subgroup ((Mat P.D P.k)ˣ × A.G) where
  carrier := {p | P.Realizes p.1 p.2}
  one_mem' := ⟨preserves_one, by simp⟩
  mul_mem' {p q} hp hq := ⟨preserves_mul hp.1 hq.1, by
    rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, hp.2, hq.2]; rfl⟩
  inv_mem' {p} hp := ⟨preserves_inv hp.1, OrbitGeom.real_inv_eq hp.2⟩

/-- The rational model. -/
abbrev km (p : rg P) : (Mat P.D P.k)ˣ := p.1.1

/-- The realization. -/
abbrev gm (p : rg P) : A.G := p.1.2

/-- An element of `Δ`. -/
def ofOver (r : Rat P) (d : r.over) : rg P :=
  ⟨(overK r d, d), (overK_mem r d).1, real_overK r d⟩

/-- An element of `Γ`. -/
def ofRat (r : Rat P) (γ : P.Γ) : rg P := ⟨(r.σ.toHomUnits γ, γ), OrbitGeom.realizes_rat r γ⟩

theorem eq_of_km {p q : rg P} (h : km p = km q) : gm p = gm q :=
  OrbitGeom.mat_injective (p.2.2.symm.trans ((congrArg (fun a : (Mat P.D P.k)ˣ => P.pr.real a) h).trans
    q.2.2))

/-- Products of short elements whose conjugates lie in the order. -/
theorem word_spec (r : Rat P) {ι : Type} (c : ι → rg P) (a : (Mat P.D P.k)ˣ) {x : A.G} {R : ℝ}
    (hc : ∀ i, cju a (km (c i)) ∈ repLat r.σ ∧ displ (gm (c i)) x ≤ R) (w : List ι) :
    (km (w.map c).prod : Mat P.D P.k) = evalW (fun i => (km (c i) : Mat P.D P.k)) w ∧
    cju a (km (w.map c).prod) ∈ repLat r.σ ∧ displ (gm (w.map c).prod) x ≤ w.length * R := by
  induction w with
  | nil =>
    refine ⟨rfl, ?_, ?_⟩
    · change cju a 1 ∈ _; rw [cju_one]; exact one_mem_repLat _
    · change (OrbitGeom.opLen A.c).len (x⁻¹ * (1 * x)) ≤ _
      simp [(OrbitGeom.opLen A.c).len_one]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_, ?_⟩
    · change (km (c i) : Mat P.D P.k) * (km (w.map c).prod : Mat P.D P.k) = _ * evalW _ w
      rw [ih.1]
    · change cju a ((km (c i) : Mat P.D P.k) * (km (w.map c).prod : Mat P.D P.k)) ∈ _
      rw [cju_mul]; exact repLat_mul_mem _ (hc i).1 ih.2.1
    · refine (displ_mul_le _ _ _).trans ((add_le_add (hc i).2 ih.2.2).trans_eq ?_)
      rw [List.length_cons]; push_cast; ring

theorem int_trace (r : Rat P) {a : (Mat P.D P.k)ˣ} {M : Mat P.D P.k}
    (h : cju a M ∈ repLat r.σ) : IsIntegral ℤ M.trace := by
  have := intLat_repLat r.σ r.integral _ h _ (one_mem_repLat _)
  rwa [mul_one, cju, trace_mul_cycle, Units.inv_mul, one_mul] at this

/-! ### Exponents -/

/-- The exponent bounding the overlap. -/
def geomExp (n e : ℕ) (d R : ℝ) : ℝ :=
  cntE n (e * d) (8 * (e * d)) +
    cntE (n * n * n) d (2 * (n * d + n * ((n + n * n : ℕ) * (R + 4))))

theorem geomExp_le (n e : ℕ) {d R : ℝ} (hd : 1 ≤ d) (hR : 0 ≤ R) :
    geomExp n e d R ≤ (geomExp n e 1 0 + geomExp n e 0 1) * (R + d) := by
  refine OrbitGeom.affine_le (f := geomExp n e) (fun d R => by unfold geomExp cntE; ring)
    ?_ ?_ ?_ hd hR <;> unfold geomExp cntE
  · positivity
  all_goals gcongr <;> norm_num

theorem cntExp_le {N N' d : ℕ} {H H' d'' : ℝ} (hN : N ≤ N') (hd : (d : ℝ) ≤ d'')
    (hH0 : 0 ≤ H) (hH : H ≤ H') : cntExp N d H ≤ cntE N' d'' H' := by
  unfold cntExp cntE; gcongr

/-! ### One coset of the torus -/

section Main
variable {r : Rat P} {γ : P.Γ} {L : Type} [Field L] [NumberField L] [Algebra P.k L]
  [IsGalois P.k L] (G : GTor P.simple.2.1 L (r.σ γ))

/-- Some `k`-point of the torus carries `(δ', u')` to within `s` of `(δ, u)`. -/
def NearG (s : ℝ) (δ : Div L G.S.r) (u : LogVec L G.S.m) (δ' : Div L G.S.r)
    (u' : LogVec L G.S.m) : Prop :=
  ∃ z, G.Rat' z ∧ dvOf z = δ - δ' ∧ ∀ τ i, |u τ i - u' τ i - lg G z τ i| ≤ s

/-- The conclusion of `exists_shift`. -/
def Shift (t : LogVec L G.S.m → A.G) : Prop :=
  ∀ u ∈ logSp G, ∀ u' ∈ logSp G, ∀ (z : Fin G.S.r → Lˣ) (a : (Mat P.D P.k)ˣ) (h : A.G),
    (a : Mat P.D P.k).map (algebraMap P.k L) = G.R.T z → P.pr.real a = mat h →
    t u * h = h * t u ∧ ∀ (x : A.G) τ i,
      |lg G z τ i + u τ i - u' τ i| ≤ A.disp ((t u)⁻¹ * h * t u') x

theorem int_of_dvOf {z : Fin G.S.r → Lˣ} (h : dvOf z = 0) (j : Fin G.S.r) :
    IsIntegral ℤ (z j : L) :=
  int_of_dp fun w => (dp_iff (z j).ne_zero).2 (congrFun (congrFun h w) j).ge

theorem norm_le_of_lg {z : Fin G.S.r → Lˣ} {τ : L →+* ℂ} (j : Fin G.S.r)
    (h : lg G z τ (G.S.s j) ≤ 4) : ‖τ (z j)‖ ≤ exp 4 := by
  have e : monoM G.S.A z (G.S.s j) = z j := congrFun (G.S.comp_monoM z) j
  simp only [lg, logOf, e] at h
  exact (log_le_iff_le_exp (by simp)).1 h

/-- Counting objects coded by points of the torus with trivial divisor and small logarithms. -/
theorem card_unit_le {α : Type} (F : Finset α) (z : α → Fin G.S.r → Lˣ) {e : ℕ}
    (hD : P.D ≤ A.n) (he : finrank P.k L ≤ e) (h0 : ∀ a ∈ F, dvOf (z a) = 0)
    (h4 : ∀ a ∈ F, ∀ τ i, lg G (z a) τ i ≤ 4)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, z a = z b → a = b) :
    (F.card : ℝ) ≤ exp (cntE A.n (e * P.deg) (8 * (e * P.deg))) := by
  have hL : (finrank ℚ L : ℝ) ≤ e * P.deg := by
    rw [← finrank_mul_finrank ℚ P.k L, mul_comm, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) (Nat.cast_nonneg _)
  have hr : G.S.r ≤ A.n := by have := G.R.card_eq; omega
  refine (card_of_code_le F (fun a j => toInt (z a j : L)) (H := 8 * (e * P.deg)) (m := 1)
    (fun a ha => ?_) fun F' hF' hc => ?_).trans ?_
  · refine (small_of_emb (fun _ => 4) (fun _ => by norm_num) fun j τ => ?_).mono ?_
    · rw [coe_toInt (int_of_dvOf G (h0 a ha) j)]
      exact norm_le_of_lg G j (h4 a ha τ _)
    · rw [sum_const, card_univ, Embeddings.card, nsmul_eq_mul]; linarith
  · exact Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => hinj a (hF' ha) b (hF' hb)
      (funext fun j => Units.ext (by
        have := congrArg (fun f => ((f j : 𝓞 L) : L)) (hc a ha b hb)
        simpa only [coe_toInt (int_of_dvOf G (h0 a (hF' ha)) j),
          coe_toInt (int_of_dvOf G (h0 b (hF' hb)) j)] using this)))
  · rw [one_mul, Fintype.card_fin]
    have := P.one_le_deg
    exact exp_le_exp.2 (cntExp_le hr hL (by positivity) le_rfl)

/-! ### Overlap at one point -/

/-- The overlap bound at `y i`. -/
theorem card_near_le (Q : Compl P.pr) (han : Aniso G) {e : ℕ} (he : finrank P.k L ≤ e)
    {t : LogVec L G.S.m → A.G} (ht : Shift G t) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : displ (γ : A.G) x ≤ R) {ι : Type} (δ : ι → Div L G.S.r) (u : ι → LogVec L G.S.m)
    (hu : ∀ i, u i ∈ logSp G) (hsep : ∀ i j, NearG G 4 (δ i) (u i) (δ j) (u j) → i = j)
    (b : ι → rg P) (hb : ∀ i, cju (km (b i)) (r.σ γ) ∈ repLat r.σ)
    (hdv : ∀ i i', ∀ d ∈ normK r, ∀ z : Fin G.S.r → Lˣ,
      bc (algebraMap P.k L) ((km (b i))⁻¹ * d * km (b i')) = G.R.T z → dvOf z = δ i' - δ i)
    (i : ι) (F : Finset (A.G × ι))
    (hF : ∀ p ∈ F, p.1 ∈ r.over ∧
      A.dst (gm (b i) * t (u i) * x) (p.1 * (gm (b p.2) * t (u p.2) * x)) ≤ 2) :
    (F.card : ℝ) ≤ exp (geomExp A.n e P.deg R) := by
  classical
  have hD : P.D ≤ A.n := OrbitGeom.dim_le Q.free A.adm.1
  let s : ι → A.G := fun j => t (u j) * x
  have hs : ∀ j, displ (γ : A.G) (s j) ≤ R := fun j => by
    have h1 := (ht _ (hu j) _ (hu j) G.z (r.σ.toHomUnits γ) γ G.eq (r.real_eq γ)).1
    have h2 := displ_conj (t (u j)) (γ : A.G) x
    rw [h1, mul_inv_cancel_right] at h2
    exact h2.trans_le hx
  let d : F → r.over := fun p => ⟨p.1.1, (hF p p.2).1⟩
  let h : F → rg P := fun p => (b i)⁻¹ * ofOver r (d p) * b p.1.2
  have hh : ∀ p : F, A.dst (s i) (gm (h p) * s p.1.2) ≤ 2 := fun p => by
    rw [← dst_left (gm (b i)), show gm (b i) * (gm (h p) * s p.1.2) =
      p.1.1 * (gm (b p.1.2) * t (u p.1.2) * x) by
        change gm (b i) * ((gm (b i))⁻¹ * p.1.1 * gm (b p.1.2) * (t (u p.1.2) * x)) = _
        group]
    simpa only [s, mul_assoc] using (hF p p.2).2
  let H : Option F → rg P := fun o => o.elim 1 h
  let c : Option F → rg P := fun o => H o * ofRat r γ * (H o)⁻¹
  have hc : ∀ o, cju (km (b i)) (km (c o)) ∈ repLat r.σ ∧ displ (gm (c o)) (s i) ≤ R + 4 := by
    rintro (_ | p)
    · change cju _ (cju 1 (r.σ γ)) ∈ _ ∧ displ (1 * (γ : A.G) * (1 : A.G)⁻¹) (s i) ≤ _
      rw [show cju (1 : (Mat P.D P.k)ˣ) (r.σ γ) = r.σ γ by simp [cju]]
      exact ⟨hb i, by rw [inv_one, one_mul, mul_one]; linarith [hs i]⟩
    · refine ⟨?_, ?_⟩
      · change cju _ (cju ((km (b i))⁻¹ * overK r (d p) * km (b p.1.2)) (r.σ γ)) ∈ _
        rw [cju_mul_left, cju_mul_left, cju_cju_inv]
        exact ((overK_mem r (d p)).2 _).2 (hb _)
      · have h1 := displ_le_add (gm (h p) * (γ : A.G) * (gm (h p))⁻¹) (gm (h p) * s p.1.2) (s i)
        rw [displ_conj, dst_symm (s i)] at h1
        change displ (gm (h p) * (γ : A.G) * (gm (h p))⁻¹) (s i) ≤ _
        linarith [hs p.1.2, hh p]
  obtain ⟨w, hw, hcode⟩ := exists_code G han (fun o => km (H o)) (fun o => (H o).2.1)
    (p₀ := none) rfl
  -- the code
  let W : F → (Fin P.D × Fin P.D) × Fin P.D → List (Option F) := fun p k =>
    List.replicate k.2 (some p) ++ w k.1
  let tr : F → (Fin P.D × Fin P.D) × Fin P.D → P.k := fun p k =>
    (km ((W p k).map c).prod : Mat P.D P.k).trace
  have htr : ∀ p k, tr p k = (cju (km (h p)) (r.σ γ) ^ (k.2 : ℕ) *
      evalW (fun o => cju (km (H o)) (r.σ γ)) (w k.1)).trace := fun p k => by
    simp only [tr, W, (word_spec r c _ hc _).1, evalW_append]
    simp [evalW]; rfl
  have hint : ∀ p k, IsIntegral ℤ (tr p k) := fun p k => int_trace r (word_spec r c _ hc _).2.1
  let R' : ℝ := (A.n + A.n * A.n : ℕ) * (R + 4)
  have hR' : 0 ≤ R' := by positivity
  have hlen : ∀ p k, displ (gm ((W p k).map c).prod) (s i) ≤ R' := fun p k => by
    refine (word_spec r c _ hc _).2.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine Nat.cast_le.2 ?_
    simp only [W, List.length_append, List.length_replicate]
    exact add_le_add (k.2.2.le.trans hD) ((hw _).trans (Nat.mul_le_mul hD hD))
  rw [← card_attach]
  refine (card_of_code_le F.attach (fun p k => toInt (tr p k))
    (H := 2 * (A.n * P.deg + A.n * R')) (m := exp (cntE A.n (e * P.deg) (8 * (e * P.deg))))
    (fun p _ => (small_of_emb _ (trProf_nonneg P.pr hR') fun k σ => by
      rw [coe_toInt (hint p k)]
      exact Q.tr_le A.adm.1 ((W p k).map c).prod.2.1 ((W p k).map c).prod.2.2 (hlen p k) σ).mono
      (mul_le_mul_of_nonneg_left (sum_trProf_le Q.free hR') zero_le_two))
    fun F' _ hF' => ?_).trans ?_
  swap
  · rw [← exp_add, exp_le_exp]
    refine add_le_add le_rfl (cntExp_le ?_ le_rfl (by unfold Arith.deg; positivity) le_rfl)
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hD) hD
  rcases F'.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simpa using (exp_pos _).le
  have key : ∀ q ∈ F', ∃ z, bc (algebraMap P.k L) (km ((h p)⁻¹ * h q)) = G.R.T z ∧
      q.1.2 = p.1.2 ∧ dvOf z = 0 ∧ ∀ τ l, lg G z τ l ≤ 4 := fun q hq => by
    obtain ⟨z, hz⟩ := hcode (some p) (some q) fun l j => by
      have := congrArg (fun f => ((f (l, j) : 𝓞 P.k) : P.k)) (hF' p hp q hq)
      simp only [coe_toInt (hint _ _)] at this
      exact (htr p (l, j)).symm.trans (this.trans (htr q (l, j)))
    have e1 : km ((h p)⁻¹ * h q) =
        (km (b p.1.2))⁻¹ * overK r ((d p)⁻¹ * d q) * km (b q.1.2) := by
      change ((km (b i))⁻¹ * overK r (d p) * km (b p.1.2))⁻¹ *
        ((km (b i))⁻¹ * overK r (d q) * km (b q.1.2)) = _
      rw [map_mul, map_inv]; group
    have hz' : bc (algebraMap P.k L) (km ((h p)⁻¹ * h q)) = G.R.T z := hz.symm
    have hdv' := hdv _ _ _ (overK_mem r _) z (e1 ▸ hz')
    have ha : (km ((h p)⁻¹ * h q) : Mat P.D P.k).map (algebraMap P.k L) = G.R.T z :=
      congrArg Units.val hz'
    have hdist : A.disp ((t (u p.1.2))⁻¹ * gm ((h p)⁻¹ * h q) * t (u q.1.2)) x ≤ 4 := by
      have : A.disp ((t (u p.1.2))⁻¹ * gm ((h p)⁻¹ * h q) * t (u q.1.2)) x =
          A.dst (gm (h p) * s p.1.2) (gm (h q) * s q.1.2) := by
        unfold Amb.disp Amb.dst
        congr 1
        change x⁻¹ * ((t (u p.1.2))⁻¹ * ((gm (h p))⁻¹ * gm (h q)) * t (u q.1.2) * x) =
          (gm (h p) * (t (u p.1.2) * x))⁻¹ * (gm (h q) * (t (u q.1.2) * x))
        group
      rw [this]
      have h1 := dst_tri (gm (h p) * s p.1.2) (s i) (gm (h q) * s q.1.2)
      rw [dst_symm (s i) (gm (h p) * s p.1.2)] at h1
      linarith [hh p, hh q]
    have hl := fun τ l => ((ht _ (hu p.1.2) _ (hu q.1.2) z _ _ ha
      ((h p)⁻¹ * h q).2.2).2 x τ l).trans hdist
    have heq : q.1.2 = p.1.2 := hsep _ _ ⟨z, (G.exists_down_iff z).1 ⟨_, ha⟩, hdv',
      fun τ l => by
        rw [show u q.1.2 τ l - u p.1.2 τ l - lg G z τ l =
          -(lg G z τ l + u p.1.2 τ l - u q.1.2 τ l) by ring, abs_neg]
        exact hl τ l⟩
    refine ⟨z, hz', heq, by rw [hdv', heq, sub_self], fun τ l => ?_⟩
    have := (le_abs_self _).trans (hl τ l)
    rw [heq] at this; linarith
  choose! z hz heq h0 h4 using key
  refine card_unit_le G F' z hD he h0 h4 fun q hq q' hq' e' => ?_
  have h1 : gm ((h p)⁻¹ * h q) = gm ((h p)⁻¹ * h q') :=
    eq_of_km (bc_inj (algebraMap P.k L) ((hz q hq).trans (e' ▸ (hz q' hq').symm)))
  have h2 : gm (h q) = gm (h q') := mul_left_cancel h1
  have h3 : q.1.2 = q'.1.2 := (heq q hq).trans (heq q' hq').symm
  refine Subtype.ext (Prod.ext ?_ h3)
  change (gm (b i))⁻¹ * q.1.1 * gm (b q.1.2) = (gm (b i))⁻¹ * q'.1.1 * gm (b q'.1.2) at h2
  rw [h3] at h2
  exact mul_left_cancel (mul_right_cancel h2)

end Main

/-- Separated pairs of divisors and log vectors give points of `G` with
bounded overlap modulo `Δ`. -/
theorem exists_geom (A : Amb) (e : ℕ) (hreal : RealC A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Arith A) (r : Rat P) (γ : P.Γ) (L : Type) [Field L] [NumberField L] [Algebra P.k L]
      [IsGalois P.k L] (G : GTor P.simple.2.1 L (r.σ γ)), 0 < G.S.r → Aniso G →
      finrank P.k L ≤ e → ∃ B : Finset (Pm L),
      ∀ (R : ℝ) (x : A.G), 0 ≤ R → A.disp γ x ≤ R →
      ∀ (ι : Type) (δ : ι → Div L G.S.r) (u : ι → LogVec L G.S.m),
        (∀ i, OkDiv G B (δ i) ∧ u i ∈ logSp G) →
        (∀ i j, NearG G 4 (δ i) (u i) (δ j) (u j) → i = j) →
        ∃ y : ι → A.G, ∀ (a : ι) (F : Finset (A.G × ι)),
          (∀ p ∈ F, p.1 ∈ r.over ∧ A.dst (y a) (p.1 * y p.2) ≤ 2) →
          (F.card : ℝ) ≤ exp (C * (R + P.deg)) := by
  refine ⟨geomExp A.n e 1 0 + geomExp A.n e 0 1, by unfold geomExp cntE; positivity, ?_⟩
  intro P r γ L _ _ _ _ G hr han he
  obtain ⟨B, hB⟩ := hreal P r γ L G hr
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  obtain ⟨t, ht⟩ := exists_shift G
  refine ⟨B, fun R x hR hx ι δ u hok hsep => ?_⟩
  obtain ⟨a, g, hag, hlat, hdv⟩ := hB ι δ fun i => (hok i).1
  exact ⟨fun i => g i * t (u i) * x, fun i F hF =>
    (card_near_le G Q han he ht hR hx δ u (fun i => (hok i).2) hsep (fun i => ⟨(a i, g i), hag i⟩)
      hlat hdv i F hF).trans (exp_le_exp.2 (geomExp_le _ _ P.one_le_deg hR))⟩

end

end LevelTheory.TG
