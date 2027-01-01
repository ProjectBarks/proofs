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

public import CubicKernel.Base
public import CubicKernel.Encoding.Base

@[expose] public section

/-! # The congruence condition -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

/-- The radical. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

theorem rad_ne (N : ℕ) : rad N ≠ 0 :=
  prod_ne_zero_iff.2 fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero

theorem dvd_rad {N p : ℕ} (h : p ∈ N.primeFactors) : p ∣ rad N := dvd_prod_of_mem _ h

theorem cop_prod {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hS : ∀ r ∈ S, r.Prime) (hpS : p ∉ S) :
    (∏ r ∈ S, r).Coprime p := Nat.Coprime.prod_left fun r hr =>
  (Nat.coprime_primes (hS r hr) hp).2 fun e => hpS (e ▸ hr)

/-- Chinese remainder counting. -/
theorem crt_count {α : Type} (T : Finset α) (f : α → M3 ℤ) (w c : ℕ → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, w p * (T.image fun x => cm p (f x)).card ≤ c p) :
    (∏ p ∈ S, w p) * (T.image fun x => cm (∏ p ∈ S, p) (f x)).card ≤ ∏ p ∈ S, c p := by
  induction S using Finset.induction_on with
  | empty => simpa using card_le_one.2 fun _ _ _ _ => Subsingleton.elim _ _
  | insert p S hpS ih =>
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hc := cop_prod (hS p (mem_insert_self _ _)) hS' hpS
    have ih := ih hS' fun r hr => h r (mem_insert_of_mem hr)
    have hp := h p (mem_insert_self _ _)
    rw [prod_insert hpS, prod_insert hpS, prod_insert hpS]
    generalize ∏ r ∈ S, r = n at *
    have key : (T.image fun x => cm (p * n) (f x)).card ≤
        (T.image fun x => cm p (f x)).card * (T.image fun x => cm n (f x)).card := by
      rw [← card_product]
      refine (card_le_card_of_injOn (fun X => (cm p (lf X), cm n (lf X))) (fun X hX => ?_)
        fun X hX Y hY e => ?_)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
        simp only [cm_congr (dvd_mul_right p n) (cm_lf (cm (p * n) (f x))),
          cm_congr (dvd_mul_left n p) (cm_lf (cm (p * n) (f x)))]
        exact mem_product.2 ⟨mem_image_of_mem (fun x => cm p (f x)) hx,
          mem_image_of_mem (fun x => cm n (f x)) hx⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hX
        obtain ⟨y, -, rfl⟩ := mem_image.1 hY
        simp only [cm_congr (dvd_mul_right p n) (cm_lf (cm (p * n) (f x))),
          cm_congr (dvd_mul_left n p) (cm_lf (cm (p * n) (f x))),
          cm_congr (dvd_mul_right p n) (cm_lf (cm (p * n) (f y))),
          cm_congr (dvd_mul_left n p) (cm_lf (cm (p * n) (f y))), Prod.mk.injEq] at e
        exact cm_eq_iff.2 fun i j => by
          push_cast
          exact (Nat.isCoprime_iff_coprime.2 hc.symm).mul_dvd (cm_eq_iff.1 e.1 i j)
            (cm_eq_iff.1 e.2 i j)

    calc _ ≤ (w p * ∏ r ∈ S, w r) * ((T.image fun x => cm p (f x)).card *
          (T.image fun x => cm n (f x)).card) := Nat.mul_le_mul_left _ key
      _ = (w p * (T.image fun x => cm p (f x)).card) * ((∏ r ∈ S, w r) *
          (T.image fun x => cm n (f x)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul hp ih

theorem prod_sl2_le (S : Finset ℕ) : ∏ p ∈ S, sl2 p ≤ 2 ^ 20 := by
  unfold sl2
  rw [prod_ite_eq']
  split_ifs <;> simp

theorem pb_add {R : Type} [CommRing R] (X A B : M3 R) : pb X (A + B) = pb X A + pb X B := by
  simp [pb, Matrix.mul_add, Matrix.add_mul]

theorem pb_smul {R : Type} [CommRing R] (X : M3 R) (k : R) (A : M3 R) :
    pb X (k • A) = k • pb X A := by
  simp [pb]

theorem cm_pb' (n : ℕ) (X B : M3 ℤ) : cm n (pb X B) = pb (cm n X) (cm n B) := cm_pb _ _ _

theorem inj3 {K : Type} {r s t : K} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Function.Injective (![r, s, t] : Vec3 K) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

section
variable {R : Req} (F : Fam R)

/-- The modulus. -/
abbrev qq : ℕ := F.N * rad F.N

theorem qq_ne : qq F ≠ 0 := mul_ne_zero F.fits.1 (rad_ne _)

theorem dvd_qq {p : ℕ} (h : p ∈ F.N.primeFactors) : p ∣ qq F :=
  (dvd_rad h).mul_left _

theorem mem_of_Qv {v : ℕ} (hv : v ∈ R.Qv) : v ∈ F.N.primeFactors := by
  refine Nat.mem_primeFactors.2 ⟨(R.adm v hv).1, Nat.dvd_of_factorization_pos ?_, F.fits.1⟩
  rw [F.fits.2.2.2 v hv]; exact Nat.one_le_iff_ne_zero.1 R.k0_pos

/-- The residue cubic. -/
def gF (p : ℕ) : Cub (ZMod p) := famG (F.N : ZMod p) (F.res p).1 (F.res p).2

theorem gF_spl {v : ℕ} [Fact v.Prime] (hv : v ∈ R.Qv) :
    ∃ r : Vec3 (ZMod v), Function.Injective r ∧ gF F v = spl r := by
  obtain ⟨r, s, t, h1, h2, h3, hr, hs, ht⟩ := F.split v hv
  have e : ∀ z, (gF F v).ev z = cub ((gA F.N (F.res v).1 (F.res v).2 : ℤ) : ZMod v)
      (gB F.N (F.res v).1 (F.res v).2) (F.res v).2 z := fun z => by
    simp [gF, famG, Cub.ev, cub, gA, gB]
  exact ⟨_, inj3 h1 h2 h3, eq_spl h1 h2 h3 ((e r).trans hr) ((e s).trans hs) ((e t).trans ht)⟩

/-- The admissible local units. -/
def VF (p : ℕ) [Fact p.Prime] : Finset (Vec3 (ZMod p)) :=
  if p ∈ R.Qv then U2 (gF F p) else U1 (gF F p)

/-- The weight of a prime. -/
def wt (R : Req) (p : ℕ) : ℕ := if p ∈ R.Qv then 2 else 1

theorem prod_wt : ∏ p ∈ F.N.primeFactors, wt R p = 2 ^ R.Qv.card := by
  unfold wt
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter,
    inter_eq_right.2 fun v hv => mem_of_Qv F hv]

/-- The local condition at `p`. -/
def LocF (p : ℕ) [Fact p.Prime] (A M : M3 ℤ) : Prop := Loc (gF F p) (VF F p) (cm p A) (cm p M)

theorem locF_le (p : ℕ) [Fact p.Prime] {A : M3 ℤ} (hA : Unimod A) :
    wt R p * (univ.filter (Loc (gF F p) (VF F p) (cm p A))).card ≤ so p := by
  refine le_trans ?_ (card_fr_le_so (unimod_cm hA p))
  unfold wt VF
  split_ifs with hv
  · obtain ⟨r, hr, e⟩ := gF_spl F hv
    have h7 := (R.adm p hv).2.1
    obtain ⟨u, h1, h2, h3⟩ := exists_inv_spl hr (two_ne (p := p) (by omega))
    rw [e]
    exact card_loc2_le h1 h2 h3 _
  · rw [one_mul]; exact card_loc1_le _

/-- The condition on integral data. -/
def Good (A M : M3 ℤ) : Prop := ∀ p ∈ F.N.primeFactors, ∀ [Fact p.Prime], LocF F p A M

/-- The congruence condition. -/
def Cond (A B : M3 (ZMod (qq F))) : Prop :=
  ∃ M : M3 ℤ, B = A + cm (qq F) ((F.N : ℤ) • M) ∧ Good F (lf A) M

theorem Good.congr {A A' M M' : M3 ℤ} (h : Good F A M) (eA : cm (qq F) A = cm (qq F) A')
    (eM : cm (rad F.N) M = cm (rad F.N) M') : Good F A' M' := by
  intro p hp _
  have := h p hp
  unfold LocF at *
  rwa [← cm_congr (dvd_qq F hp) eA, ← cm_congr (dvd_rad hp) eM]

theorem Cond.inv (g : Gq (qq F)) {A B : M3 (ZMod (qq F))} (h : Cond F A B) :
    Cond F (pb (mt g) A) (pb (mt g) B) := by
  obtain ⟨M, rfl, hM⟩ := h
  refine ⟨pb (lf (mt g)) M, ?_, fun p hp _ => ?_⟩
  · rw [pb_add, ← pb_smul, cm_pb', cm_lf]
  · unfold LocF
    rw [cm_congr (dvd_qq F hp) (X := lf (pb (mt g) A)) (Y := pb (lf (mt g)) (lf A))
      (by rw [cm_lf, cm_pb', cm_lf, cm_lf]), cm_pb', cm_pb']
    exact (hM p hp).pb (det_rd (dvd_qq F hp) g)

/-- The number of admissible second forms. -/
theorem count_good {α : Type} (T : Finset α) (f : α → M3 ℤ) {A : M3 ℤ} (hA : Unimod A)
    (h : ∀ x ∈ T, Good F A (f x)) :
    2 ^ R.Qv.card * (T.image fun x => cm (rad F.N) (f x)).card ≤
      ∏ p ∈ F.N.primeFactors, so p := by
  rw [← prod_wt F]
  refine crt_count T f _ _ _ (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (locF_le F p hA)
  intro X hX
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
  exact mem_filter.2 ⟨mem_univ _, h x hx p hp⟩

/-! ### Covering -/

theorem gF_eq {P Q : ℤ} (hF : F.Mem P Q) {p : ℕ} (hp : p ∈ F.N.primeFactors) :
    gF F p = famG (F.N : ZMod p) P Q := by
  obtain ⟨h1, h2⟩ := hF p hp
  rw [gF, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h1,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h2]

theorem cond_enc {P Q : ℤ} (hF : F.Mem P Q) (E : Enc R F.N P Q) :
    Cond F (cm _ E.A) (cm _ E.B) := by
  refine ⟨E.C, by rw [E.B_eq, cm_add], Good.congr F (A := E.A) ?_ (cm_lf _).symm rfl⟩
  intro p hp _
  unfold LocF
  rw [gF_eq F hF hp]
  have hn : (famG (F.N : ZMod p) P Q).nrm (vmap (zc (ZMod p)) E.s) = 1 := by
    rw [← famG_cast, Cub.nrm_map, E.nrm, map_one]
  refine ⟨vmap (zc (ZMod p)) E.s, ?_, 1, hn, det_one, ?_, ?_⟩
  · unfold VF
    split_ifs with hv
    · obtain ⟨r, hr, e⟩ := gF_spl F hv
      rw [gF_eq F hF hp] at e
      rw [e] at hn
      rw [gF_eq F hF hp, e]
      exact mem_U2_spl hr hn fun i => E.loc p hv _ (e ▸ ev_spl i)
    · rw [gF_eq F hF hp]; exact (mem_U1 _).2 hn
  · rw [pb_one, ← famG_cast, Cub.gram_map]; rfl
  · rw [pb_one, ← famG_cast, ← Cub.gen_map (zc (ZMod p)), Cub.mul_map, Cub.gram_map]; rfl

end

end

end CubicKernel.Arith.En
