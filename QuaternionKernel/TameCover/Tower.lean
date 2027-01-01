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

public import QuaternionKernel.TameCover.Descent
public import QuaternionKernel.Squares.Rank

/-!
# The tower `k ⊆ k(√d) ⊆ k(√d, ζ_q)`

Coordinates and embeddings of `k(√d)`, and the descent of `KummerPair` from
`k(√d, ζ_q)` to `k(√d)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TameCover

open NumberField IsDedekindDomain
open QuaternionKernel.Local
open QuaternionKernel (Kv Place ordv OrdGe resCard LocSq)
open QuaternionKernel.Squares (IntAt up intAt_one intAt_zero QE toQ scE cjE rtE quoE nm)
open Inputs (LocPow KummerPair Good qnrd qconj rootAt evAt qloc)

variable {k : Type} [Field k] [NumberField k] {d : k} [Fact (¬ IsSquare d)]

/-! ### Coordinates -/

/-- Coordinates of an element of `k(√d)`. -/
def crd (α : QE d) : k × k := ((toQ α).re, (toQ α).im)

/-- The element of `k(√d)` with given coordinates. -/
def ofC (x : k × k) : QE d := ⟨⟨x.1, x.2⟩⟩

theorem crd_ofC (x : k × k) : crd (ofC x : QE d) = x := rfl

theorem crd_cj (α : QE d) : crd (cjE α) = qconj (crd α) := by
  simp [crd, qconj, QuaternionKernel.Squares.toQ_cj]

theorem qnrd_crd (α : QE d) : qnrd d (crd α) = nm (toQ α) := by
  simp only [qnrd, crd, nm]; ring

theorem decomp (α : QE d) : α = scE (crd α).1 + scE (crd α).2 * rtE d := by
  apply toQ.injective
  rw [map_add, map_mul, QuaternionKernel.Squares.toQ_sc, QuaternionKernel.Squares.toQ_sc]
  change toQ α = _ + _ * QuaternionKernel.Squares.rt d
  ext <;> simp [crd]

theorem crd_add_cj (α : QE d) : α + cjE α = scE (2 * (crd α).1) := QuaternionKernel.Squares.add_cjE α

theorem crd_sub_cj (α : QE d) : α - cjE α = scE (2 * (crd α).2) * rtE d := by
  conv_lhs => rw [decomp (cjE α), crd_cj]
  conv_lhs => lhs; rw [decomp α]
  simp only [qconj, map_mul, map_neg, map_ofNat]; ring

theorem quoE_eq (α : QE d) (h : α ≠ 0) : quoE α = α / cjE α :=
  eq_div_of_mul_eq (QuaternionKernel.Squares.cjE_ne_zero h) (QuaternionKernel.Squares.quoE_mul α h)

theorem cj_quoE {α : QE d} (h : α ≠ 0) : cjE (quoE α) = (quoE α)⁻¹ :=
  eq_inv_of_mul_eq_one_right (QuaternionKernel.Squares.quoE_mul_cj h)

/-! ### Embeddings -/

/-- The embedding of `k(√d)` over `f` sending `√d` to `s`. -/
def homE {M : Type} [Field M] (f : k →+* M) (s : M) (hs : s * s = f d) : QE d →+* M :=
  letI : _root_.Algebra k M := f.toAlgebra
  ((QuadraticAlgebra.lift ⟨s, by
    rw [_root_.Algebra.smul_def, mul_one, zero_smul, add_zero]; exact hs⟩ :
      QuaternionKernel.Squares.QF d →ₐ[k] M).comp (toQ (F := d)).toAlgHom).toRingHom

variable {M : Type} [Field M] {f : k →+* M} {s : M} (hs : s * s = f d)

theorem homE_apply (α : QE d) : homE f s hs α = f (crd α).1 + f (crd α).2 * s := by
  letI : _root_.Algebra k M := f.toAlgebra
  change (crd α).1 • (1 : M) + (crd α).2 • s = _
  rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, mul_one]; rfl

theorem homE_sc (c : k) : homE f s hs (scE c) = f c := by
  rw [homE_apply]; simp [crd]

theorem homE_cj (α : QE d) : homE f s hs (cjE α) = f (crd α).1 - f (crd α).2 * s := by
  rw [homE_apply, crd_cj]; simp [qconj, sub_eq_add_neg]

theorem homE_quoE {α : QE d} (h : α ≠ 0) :
    homE f s hs (quoE α) = homE f s hs α / homE f s hs (cjE α) := by rw [quoE_eq α h, map_div₀]

theorem rootAt_mul {v : Place k} (h : LocSq v d) : rootAt v d * rootAt v d = emb v d := by
  obtain ⟨r, hr⟩ := h
  exact Classical.epsilon_spec (p := fun s : Kv v => s * s = algebraMap k (Kv v) d) ⟨r, hr.symm⟩

/-- The embedding of `k(√d)` into `k_v` used by `evAt`. -/
def homV {v : Place k} (h : LocSq v d) : QE d →+* Kv v := homE (emb v) _ (rootAt_mul h)

theorem homV_sc {v : Place k} (h : LocSq v d) (c : k) : homV h (scE c) = emb v c := homE_sc _ c

theorem evAt_crd {v : Place k} (h : LocSq v d) (α : QE d) : evAt v d (crd α) = homV h α :=
  (homE_apply _ α).symm

/-- The conjugate embedding. -/
def cjH {v : Place k} (ι : QE d →+* Kv v) : QE d →+* Kv v :=
  ι.comp (cjE (F := d)).toAlgHom.toRingHom

theorem cjH_apply {v : Place k} (ι : QE d →+* Kv v) (α : QE d) : cjH ι α = ι (cjE α) := rfl

theorem cjH_sc {v : Place k} {ι : QE d →+* Kv v} (hc : ∀ c, ι (scE c) = emb v c) (c : k) :
    cjH ι (scE c) = emb v c := by rw [cjH_apply, QuaternionKernel.Squares.cjE_sc, hc]

/-! ### Extending embeddings to `F` -/

section Ext

variable {F : Type} [Field F] [NumberField F] [_root_.Algebra (QE d) F] {q : ℕ} [NeZero q]
  [IsCyclotomicExtension {q} (QE d) F]

theorem exists_ext (ι : QE d →+* M) {r : M} (hr : IsPrimitiveRoot r q) :
    ∃ ι' : F →+* M, ∀ x, ι' (algebraMap (QE d) F x) = ι x := by
  letI : _root_.Algebra (QE d) M := ι.toAlgebra
  obtain ⟨e⟩ := cyc_nonempty_hom (L := QE d) (F := F) hr
  exact ⟨e.toRingHom, e.commutes⟩

end Ext

/-! ### Descent -/

/-- The condition on the second place in `KummerPair`. -/
def Second {F : Type} [Field F] [NumberField F] (q : ℕ) (a : F) (p : Place F)
    (V : Finset (Place F)) : Place F ⊕ InfinitePlace F → Prop
  | .inl r => r ≠ p ∧ r ∉ V ∧ ¬ (q : ℤ) ∣ ordv r a
  | .inr w => q = 2 ∧ w.IsReal ∧ (w.embedding a).re < 0

/-- `x` is a unit and a `q`-th power. -/
def UPow {M : Type} [Field M] [LField M] (q : ℕ) (x : M) : Prop := vl x = 1 ∧ ∃ z : M, z ^ q = x

theorem upow_one {M : Type} [Field M] [LField M] (q : ℕ) : UPow q (1 : M) :=
  ⟨map_one _, 1, one_pow _⟩

theorem UPow.mul {M : Type} [Field M] [LField M] {q : ℕ} {x y : M} (hx : UPow q x)
    (hy : UPow q y) : UPow q (x * y) := by
  obtain ⟨hx, z, rfl⟩ := hx
  obtain ⟨hy, w, rfl⟩ := hy
  exact ⟨unit_mul hx hy, z * w, mul_pow _ _ _⟩

theorem upow_prod {M : Type} [Field M] [LField M] {q : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → M) (h : ∀ i ∈ s, UPow q (f i)) : UPow q (∏ i ∈ s, f i) :=
  Finset.prod_induction f (UPow q) (fun _ _ => UPow.mul) (upow_one q) h

/-- `x` and `y` pair to zero under every tame symbol. -/
def Orth {M : Type} [Field M] [LField M] (q : ℕ) (x y : M) : Prop :=
  (∃ z : M, z ^ q = x) ∨ (∃ z : M, z ^ q = y) ∨ ((q : ℤ) ∣ ord x ∧ (q : ℤ) ∣ ord y)

theorem Orth.mul {M : Type} [Field M] [LField M] {q : ℕ} {x y y' : M} (hy : y ≠ 0)
    (hy' : y' ≠ 0) (h : Orth q x y) (h' : Orth q x y') : Orth q x (y * y') := by
  rcases h with h | ⟨z, rfl⟩ | ⟨h1, h2⟩
  · exact .inl h
  · rcases h' with h' | ⟨w, rfl⟩ | ⟨h1, h2⟩
    · exact .inl h'
    · exact .inr (.inl ⟨z * w, mul_pow _ _ _⟩)
    · exact .inr (.inr ⟨h1, by rw [ord_mul hy hy', ord_pow]; exact dvd_add (dvd_mul_right _ _) h2⟩)
  · rcases h' with h' | ⟨w, rfl⟩ | ⟨-, h3⟩
    · exact .inl h'
    · exact .inr (.inr ⟨h1, by rw [ord_mul hy hy', ord_pow]; exact dvd_add h2 (dvd_mul_right _ _)⟩)
    · exact .inr (.inr ⟨h1, by rw [ord_mul hy hy']; exact dvd_add h2 h3⟩)

theorem Orth.inv {M : Type} [Field M] [LField M] {q : ℕ} {x y : M} (h : Orth q x y) :
    Orth q x⁻¹ y⁻¹ := by
  rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨h1, h2⟩
  · exact .inl ⟨z⁻¹, inv_pow _ _⟩
  · exact .inr (.inl ⟨z⁻¹, inv_pow _ _⟩)
  · exact .inr (.inr ⟨by rwa [ord_inv, dvd_neg], by rwa [ord_inv, dvd_neg]⟩)

theorem orth_prod {M : Type} [Field M] [LField M] {q : ℕ} {ι : Type} {x : M} (s : Finset ι)
    (f : ι → M) (hf : ∀ i, f i ≠ 0) (h : ∀ i ∈ s, Orth q x (f i)) : Orth q x (∏ i ∈ s, f i) :=
  (Finset.prod_induction f (fun y => y ≠ 0 ∧ Orth q x y)
    (fun _ _ h h' => ⟨mul_ne_zero h.1 h'.1, h.2.mul h.1 h'.1 h'.2⟩)
    ⟨one_ne_zero, .inr (.inl ⟨1, one_pow _⟩)⟩ fun i hi => ⟨hf i, h i hi⟩).2

/-- Transfer of being a local `q`-th power, for arbitrary nonzero `x`. -/
theorem pow_of_locPow {E : Type} [Field E] [NumberField E] {v : Place k} {q : ℕ}
    (hq : vl (q : Kv v) = 1) {j : k →+* E} {ι : E →+* Kv v} {W : Place E} (h : Ind v ι W)
    (hc : ∀ c, ι (j c) = emb v c) {x : E} (hx : x ≠ 0) (hp : LocPow q W x) :
    ∃ z : Kv v, z ^ q = ι x := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hx' : ι x ≠ 0 := (map_ne_zero ι).2 hx
  obtain ⟨w, hw⟩ := hp
  rw [← emb_eq] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hq0, eq_comm, map_eq_zero] at hw; exact hx hw
  obtain ⟨c, hc1⟩ := v.valuation_surjective k (WithZero.exp (-ord w))
  have hco : ord (emb v c) = ord w := by rw [ord, vl_emb, hc1, WithZero.log_exp, neg_neg]
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc1; exact WithZero.exp_ne_zero hc1.symm
  have hc2 : emb v c ≠ 0 := (map_ne_zero _).2 hc0
  have hj0 : j c ≠ 0 := (map_ne_zero _).2 hc0
  have hu : W.valuation E (x / j c ^ q) = 1 := by
    rw [h.unit, map_div₀, map_pow, hc, vl_eq_one_iff, div_eq_mul_inv]
    have hcq := pow_ne_zero q hc2
    refine ⟨mul_ne_zero hx' (inv_ne_zero hcq), ?_⟩
    rw [ord_mul hx' (inv_ne_zero hcq), ord_inv, ord_pow, hco, ← h.ordv, ← ord_emb, ← hw, ord_pow,
      add_neg_cancel]
  obtain ⟨z, hz⟩ := (locPow_iff_of_ind hq h hc hu).1 ⟨w / emb W (j c), by
    rw [← emb_eq, div_pow, hw, map_div₀, map_pow]⟩
  refine ⟨z * emb v c, ?_⟩
  rw [mul_pow, hz, map_div₀, map_pow, hc, div_mul_cancel₀ _ (pow_ne_zero _ hc2)]

/-- A depth that works on a finite set. -/
theorem exists_depth {F : Type} [Field F] [NumberField F] (V : Finset (Place F)) (D : F) :
    ∃ m : ℕ, ∀ W ∈ V, ordv W D ≤ m :=
  ⟨V.sup fun W => (ordv W D).toNat, fun W hW =>
    (Int.self_le_toNat _).trans (by exact_mod_cast Finset.le_sup (f := fun W => (ordv W D).toNat) hW)⟩

section Desc

variable {F : Type} [Field F] [NumberField F] [_root_.Algebra (QE d) F] [IsGalois (QE d) F]
  {q : ℕ} [NeZero q] [IsCyclotomicExtension {q} (QE d) F]

/-- The embedding `ι ∘ g`. -/
def tw {v : Place k} (ι : F →+* Kv v) (g : F ≃ₐ[QE d] F) : F →+* Kv v :=
  ι.comp g.toAlgHom.toRingHom

/-- **Descent of `KummerPair`.** Let `a ∈ k(√d)` have norm one and valuation one under
`ι : k(√d) → k_v`. Given a second place of `F` outside `v`, there is `s ∈ k(√d)`, congruent
to `1` modulo `D` above `B`, such that `ι s` is a unit and no `q`-th power, `ι s̄` is a
unit `q`-th power, and `a`, `s` pair to zero at every other good place with `q`-th roots
of unity. -/
theorem descent (K : KummerPair F) (hq : q.Prime) {v : Place k} (hg : Good q v)
    (hdv : q ∣ resCard v - 1) {ι : QE d →+* Kv v} (hc : ∀ c, ι (scE c) = emb v c)
    {a : QE d} (ha : a ≠ 0) (hai : cjE a = a⁻¹) (ha1 : ord (ι a) = 1)
    (B : Finset (Place k)) (hvB : v ∉ B) {D : k} (hD : D ≠ 0)
    (hDi : ∀ u ∈ B, IntAt u D)
    (r : Place F ⊕ InfinitePlace F)
    (hr : ∀ p : Place F, und k (und (QE d) p) = v →
      Second q (algebraMap (QE d) F a) p (above F (above (QE d) B)) r)
    (hrv : ∀ r', r = .inl r' → und k (und (QE d) r') ≠ v) :
    ∃ s : QE d, s ≠ 0 ∧ (∀ w : Place (QE d), und k w ∈ B → Cong1 w (scE D) s) ∧
      vl (ι s) = 1 ∧ (¬ ∃ z : Kv v, z ^ q = ι s) ∧ UPow q (ι (cjE s)) ∧
      ∀ u : Place k, u ≠ v → u ∉ B → (∀ r', r = .inl r' → und k (und (QE d) r') ≠ u) →
        Good q u → q ∣ resCard u - 1 → ∀ ι' : QE d →+* Kv u, (∀ c, ι' (scE c) = emb u c) →
          Orth q (ι' a) (ι' s) := by
  classical
  have hqv := vl_natCast_good hg
  obtain ⟨ζ, hζ⟩ := exists_primRoot hq hqv (by rwa [q_adic])
  set a' := algebraMap (QE d) F a with ha'
  have ha'0 : a' ≠ 0 := by simpa [ha'] using ha
  have hnd : ∀ m : ℤ, m = 1 ∨ m = -1 → ¬ (q : ℤ) ∣ m := by
    rintro m (rfl | rfl) h
    · exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
    · exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) (dvd_neg.1 h))
  -- embeddings of `F` over `ι` and over its conjugate
  obtain ⟨ι₁, h₁⟩ := exists_ext (F := F) ι hζ
  obtain ⟨ι₂, h₂⟩ := exists_ext (F := F) (cjH ι) hζ
  let j : k →+* F := (algebraMap (QE d) F).comp (algebraMap k (QE d))
  have c₁ : ∀ g c, tw ι₁ g (j c) = emb v c := fun g c => by
    change ι₁ (g (algebraMap (QE d) F (scE c))) = _; rw [g.commutes, h₁, hc]
  have c₂ : ∀ g c, tw ι₂ g (j c) = emb v c := fun g c => by
    change ι₂ (g (algebraMap (QE d) F (scE c))) = _; rw [g.commutes, h₂, cjH_sc hc]
  have a₁ : ∀ g, ord (tw ι₁ g a') = 1 := fun g => by
    change ord (ι₁ (g (algebraMap (QE d) F a))) = _; rwa [g.commutes, h₁]
  have a₂ : ∀ g, ord (tw ι₂ g a') = -1 := fun g => by
    change ord (ι₂ (g (algebraMap (QE d) F a))) = _
    rw [g.commutes, h₂, cjH_apply, hai, map_inv₀, ord_inv, ha1]
  choose W₁ hW₁ using fun g => exists_ind' (c₁ g)
  choose W₂ hW₂ using fun g => exists_ind' (c₂ g)
  have hund : ∀ (ι' : F →+* Kv v) (W : Place F), Ind v ι' W → (∀ c, ι' (j c) = emb v c) →
      und k (und (QE d) W) = v := fun ι' W hW h => by
    ext c
    rw [mem_und, mem_und, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), hW]
    change vl (ι' (j c)) < 1 ↔ _
    rw [h, vl_emb]
  have u₁ := fun g => hund _ _ (hW₁ g) (c₁ g)
  have u₂ := fun g => hund _ _ (hW₂ g) (c₂ g)
  -- the place `p`
  set p := W₁ 1 with hp
  have hrp := hr p (u₁ 1)
  set V := above F (above (QE d) B) with hV
  have nV : ∀ W : Place F, und k (und (QE d) W) = v → W ∉ V := fun W hW h =>
    hvB (hW ▸ mem_above.1 (mem_above.1 h))
  obtain ⟨m, hm⟩ := exists_depth V (j D)
  obtain ⟨b, hb0, hbV, hbp, hbp', hbx, hbw⟩ := K q hq ⟨_, IsCyclotomicExtension.zeta_spec q (QE d) F⟩
    a' ha'0 p r V m ((hW₁ 1).notMem hqv) (by rw [(hW₁ 1).ordv]; exact hnd _ (.inl (a₁ 1)))
    (nV p (u₁ 1)) (by rcases r with r | r <;> exact hrp)
  have other : ∀ (ι' : F →+* Kv v) (W : Place F), Ind v ι' W → (∀ c, ι' (j c) = emb v c) →
      W ≠ p → (ord (ι' a') = 1 ∨ ord (ι' a') = -1) → UPow q (ι' b) := fun ι' W hW h hne ho => by
    have hu := hund ι' W hW h
    obtain ⟨h1, h2⟩ := hbw W hne (fun e => hrv W e hu) (nV W hu) (hW.notMem hqv)
      (by rw [hW.ordv]; exact hnd _ ho)
    exact ⟨hW.unit.1 h1, (locPow_iff_of_ind hqv hW h h1).1 h2⟩
  have ne₁ : ∀ g, g ≠ 1 → W₁ g ≠ p := fun g hg1 e => by
    apply hg1
    apply cyc_aut_ext (q := q)
    have hζF := IsCyclotomicExtension.zeta_spec q (QE d) F
    have := sm_sub_of_ind (hW₁ 1) (show Ind v (tw ι₁ g) p from e ▸ hW₁ g) (c₁ 1) (c₁ g) (IsCyclotomicExtension.zeta q (QE d) F)
    have hroot : ∀ g : F ≃ₐ[QE d] F, tw ι₁ g (IsCyclotomicExtension.zeta q (QE d) F) ^ q = 1 := fun g => by
      rw [← map_pow, hζF.pow_eq_one, map_one]
    exact ι₁.injective (eq_of_sm_sub_root hqv (hroot g) (hroot 1) this)
  have ne₂ : ∀ g, W₂ g ≠ p := fun g e => by
    have := a₂ g
    rw [← (hW₂ g).ordv, e, hp, (hW₁ 1).ordv, a₁] at this
    norm_num at this
  have n₁ : ι (_root_.Algebra.norm (QE d) b) = ∏ g : F ≃ₐ[QE d] F, tw ι₁ g b := by
    rw [← h₁, _root_.Algebra.norm_eq_prod_automorphisms, map_prod]; rfl
  have n₂ : ι (cjE (_root_.Algebra.norm (QE d) b)) = ∏ g : F ≃ₐ[QE d] F, tw ι₂ g b := by
    rw [← cjH_apply, ← h₂, _root_.Algebra.norm_eq_prod_automorphisms, map_prod]; rfl
  have rest : UPow q (∏ g ∈ (Finset.univ : Finset (F ≃ₐ[QE d] F)).erase 1, tw ι₁ g b) :=
    upow_prod _ _ fun g hg' => other _ _ (hW₁ g) (c₁ g) (ne₁ g (Finset.ne_of_mem_erase hg'))
      (.inl (a₁ g))
  have main : vl (tw ι₁ 1 b) = 1 := (hW₁ 1).unit.1 hbp
  refine ⟨_root_.Algebra.norm (QE d) b, (_root_.Algebra.norm_ne_zero_iff).2 hb0,
    fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · exact cong1_norm (QuaternionKernel.Squares.scE_ne_zero hD) ((intAt_ext w D).2 (hDi _ hw)) fun W hW =>
      have hWV : W ∈ V := mem_above.2 (mem_above.2 (hW ▸ hw))
      cong1_of_ordGe (by simpa [j] using hD) (hm W hWV) (hbV W hWV)
  · rw [n₁, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact unit_mul main rest.1
  · rintro ⟨z, hz⟩
    obtain ⟨hr1, w, hw⟩ := rest
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hq.ne_zero] at hw
      exact ne_zero_of_unit hr1 hw.symm
    refine hbp' ((locPow_iff_of_ind hqv (hW₁ 1) (c₁ 1) hbp).2 ⟨z / w, ?_⟩)
    rw [div_pow, hz, n₁, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hw,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hw0)]
  · rw [n₂]
    exact upow_prod _ _ fun g _ => other _ _ (hW₂ g) (c₂ g) (ne₂ g) (.inr (a₂ g))
  · intro u huv huB hru hgu hdu ι' hc'
    have hqu := vl_natCast_good hgu
    obtain ⟨ξ, hξ⟩ := exists_primRoot hq hqu (by rwa [q_adic])
    obtain ⟨ι₃, h₃⟩ := exists_ext (F := F) ι' hξ
    have n₃ : ι' (_root_.Algebra.norm (QE d) b) = ∏ g : F ≃ₐ[QE d] F, tw ι₃ g b := by
      rw [← h₃, _root_.Algebra.norm_eq_prod_automorphisms, map_prod]; rfl
    rw [n₃]
    refine orth_prod _ _ (fun g => (map_ne_zero (tw ι₃ g)).2 hb0) fun g _ => ?_
    have c₃ : ∀ c, tw ι₃ g (j c) = emb u c := fun c => by
      change ι₃ (g (algebraMap (QE d) F (scE c))) = _; rw [g.commutes, h₃, hc']
    have a₃ : tw ι₃ g a' = ι' a := by
      change ι₃ (g (algebraMap (QE d) F a)) = _; rw [g.commutes, h₃]
    obtain ⟨W, hW⟩ := exists_ind' c₃
    have hu : und k (und (QE d) W) = u := by
      ext c
      rw [mem_und, mem_und, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F),
        ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), hW]
      change vl (tw ι₃ g (j c)) < 1 ↔ _
      rw [c₃, vl_emb]
    have hne : W ≠ p := fun e => huv (hu.symm.trans (e ▸ u₁ 1))
    have hrW : r ≠ .inl W := fun e => hru W e hu
    have hWV : W ∉ V := fun h => huB (hu ▸ mem_above.1 (mem_above.1 h))
    have hWt := hW.notMem hqu
    rw [← a₃]
    by_cases hda : (q : ℤ) ∣ ordv W a'
    · rcases hbx W hne hrW hWV hWt with h | h
      · rw [hW.ordv] at h hda; exact .inr (.inr ⟨hda, h⟩)
      · exact .inl (pow_of_locPow hqu hW c₃ ha'0 h)
    · obtain ⟨h1, h2⟩ := hbw W hne hrW hWV hWt hda
      exact .inr (.inl ((locPow_iff_of_ind hqu hW c₃ h1).1 h2))

end Desc

end TameCover

end
