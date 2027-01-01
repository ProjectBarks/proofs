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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Ob.Cub
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Construction of the request -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup

noncomputable section
/-- `d`-scaling of a cubic. -/
def sc (d : ℕ) (g : Cub) : Cub := ⟨d * g.a, d ^ 2 * g.b, d ^ 3 * g.c⟩

theorem exists_unsc {d : ℕ} {f g : Cub} (h : f.Cong (d ^ 3) (sc d g)) : ∃ u, f = sc d u := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  simp only [sc] at ha hb hc
  push_cast at ha hb hc
  exact ⟨⟨g.a + d ^ 2 * a, g.b + d * b, g.c + c⟩, Cub.ext (by simp only [sc]; linear_combination ha)
    (by simp only [sc]; linear_combination hb) (by simp only [sc]; linear_combination hc)⟩

theorem cong_unsc {d n : ℕ} (hd : d ≠ 0) {u g : Cub} (h : (sc d u).Cong (d ^ 3 * n) (sc d g)) :
    u.Cong n g := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  simp only [sc] at ha hb hc
  push_cast at ha hb hc
  have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hd
  refine ⟨⟨d ^ 2 * a, mul_left_cancel₀ hd0 (by linear_combination ha)⟩,
    ⟨d * b, mul_left_cancel₀ (pow_ne_zero 2 hd0) (by linear_combination hb)⟩,
    ⟨c, mul_left_cancel₀ (pow_ne_zero 3 hd0) (by linear_combination hc)⟩⟩

theorem coprime_of_primes {m : ℕ} {x : ℤ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ x) : IsCoprime x (m : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  by_contra hne
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hne
  exact h p hp h2 (Int.natCast_dvd.2 h1)

/-- The class at the fixed primes. -/
def baseCls (m c K : ℕ) (hm : m ≠ 0) (hc : 0 < c) (hK : 3 * c < K) (f₀ : Cub)
    (hu : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ f₀.c) : Cls where
  M := m ^ K
  R := m
  Dw := (m ^ c) ^ 3
  Dh := 1
  res := sc (m ^ c) f₀
  ne := ⟨pow_ne_zero _ hm, hm, pow_ne_zero _ (pow_ne_zero _ hm), one_ne_zero⟩
  dw := by rw [← pow_mul, ← pow_succ]; exact pow_dvd_pow m (by omega)
  dh := by rw [one_mul]; exact dvd_pow_self m (by omega)
  supp := fun p hp h => hp.dvd_of_dvd_pow h
  ew := ⟨-f₀.c, by simp only [sc]; push_cast; ring, (coprime_of_primes hm hu).neg_left⟩
  eh := Exact.one (coprime_of_primes hm fun p hp hpm hd => by
    have : (p : ℤ) ∣ ((m ^ c : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (hpm.trans (dvd_pow_self m hc.ne'))
    obtain ⟨t, ht⟩ := this
    have h1 : (p : ℤ) ∣ (sc (m ^ c) f₀).nh - 1 :=
      ⟨t * (f₀.a + (m ^ c : ℕ) * f₀.b + (m ^ c : ℕ) ^ 2 * f₀.c), by
        simp only [sc, Cub.nh]; linear_combination (f₀.a + (m ^ c : ℕ) * f₀.b +
          (m ^ c : ℕ) ^ 2 * f₀.c) * ht⟩
    have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub hd h1
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2))

/-- No root modulo `p`. -/
def IrrMod (p : ℕ) (g : Cub) : Prop := ∀ z : ℤ, ¬ (p : ℤ) ∣ cv g z

theorem IrrMod.of_cong {p : ℕ} {f g : Cub} (h : IrrMod p g) (hc : f.Cong p g) : IrrMod p f :=
  fun z hz => h z (by simpa using dvd_sub hz (cong_cv hc z))

theorem IrrMod.noRoot {p : ℕ} {g : Cub} (h : IrrMod p g) : NoRoot (-g.a) g.b (-g.c) := by
  intro x hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_cub hx)
  have : x = z := hz.symm
  subst this
  refine h z ?_
  have : cv g z = 0 := by
    have : ((cv g z : ℤ) : ℚ) = 0 := by rw [cv, cast_cub]; exact hx
    exact_mod_cast this
  rw [this]; exact dvd_zero _

theorem noRoot_sc {d : ℕ} (hd : d ≠ 0) {g : Cub} (h : NoRoot (-g.a) g.b (-g.c)) :
    NoRoot (-(sc d g).a) (sc d g).b (-(sc d g).c) := by
  intro x hx
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  refine h (x / d) ?_
  simp only [sc, cub] at hx ⊢
  push_cast at hx ⊢
  field_simp
  linear_combination hx

variable {L : Type} [Field L] [NumberField L]

theorem exists_u {d : ℕ} (hd : d ≠ 0) {g : Cub} {w : 𝓞 L}
    (hw : cub ((-(sc d g).a : ℤ) : 𝓞 L) (sc d g).b ((-(sc d g).c : ℤ) : 𝓞 L) w = 0) :
    ∃ u : 𝓞 L, w = (d : 𝓞 L) * u ∧ cub ((-g.a : ℤ) : 𝓞 L) g.b ((-g.c : ℤ) : 𝓞 L) u = 0 := by
  have hw' := cub_coe hw
  have hd0 : (d : L) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hu : cub ((-g.a : ℤ) : L) g.b ((-g.c : ℤ) : L) ((w : L) / d) = 0 := by
    simp only [sc, cub] at hw' ⊢
    push_cast at hw' ⊢
    field_simp
    linear_combination hw'
  refine ⟨⟨_, isIntegral_of_cub hu⟩, RingOfIntegers.ext ?_, cub_of_coe hu⟩
  change (w : L) = (((d : 𝓞 L) : L)) * ((w : L) / d)
  rw [show (((d : 𝓞 L) : L)) = d by simp, mul_div_cancel₀ _ hd0]

/-- Self-duality for `w = d u`. -/
theorem selfDual_sc {d : ℕ} (hd : d ≠ 0) {g : Cub} (hg : NoRoot (-g.a) g.b (-g.c)) {w : 𝓞 L}
    (F : Cf (sc d g) L w) (hdef : ∀ p ∈ (idx w).primeFactors, ¬ Def p (-g.a) g.b (-g.c)) :
    SelfDual d w := by
  obtain ⟨u, rfl, hu⟩ := exists_u hd F.rt
  have hle : ord ((d : 𝓞 L) * u) ≤ ord u := by
    change Algebra.adjoin ℤ _ ≤ Algebra.adjoin ℤ ({u} : Set (𝓞 L))
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2
      (mul_mem (natCast_mem _ d) (Algebra.self_mem_adjoin_singleton ℤ u)))
  have hidx : (ord u).index = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h0 := ((Emb.any F.deg).idx_pos hg hu).ne'
    have h0' := ((Emb.any F.deg).idx_pos F.nr F.rt).ne'
    exact hdef p (Nat.mem_primeFactors.2 ⟨hp, hpd.trans (AddSubgroup.index_dvd_of_le hle), h0'⟩)
      (crit_of_dvd (Emb.any F.deg) hg hu (Nat.mem_primeFactors.2 ⟨hp, hpd, h0⟩)).1
  have e1 : -(sc d g).a = d * -g.a := by simp only [sc]; ring
  have e2 : -(sc d g).c = d ^ 3 * -g.c := by simp only [sc]; ring
  have := F.nr
  rw [e1, e2] at this
  exact selfDual_of hd F.deg hg hu this hidx

/-! ## The request -/

/-- The data determining the request. -/
structure Spec where
  m : ℕ
  c : ℕ
  K : ℕ
  f₀ : Cub
  A : Finset ℕ
  e : ℕ
  m_ne : m ≠ 0
  m_one : m ≠ 1
  c_pos : 0 < c
  K_ge : 3 * c < K
  irr : ∀ p : ℕ, p.Prime → p ∣ m → IrrMod p f₀
  unit : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ f₀.c
  e_pos : 0 < e
  aux : ∀ p ∈ A, p.Prime ∧ 7 < p ∧ ¬ p ∣ m

namespace Spec
variable (S : Spec)

/-- `d = m^c`. -/
def d : ℕ := S.m ^ S.c

theorem d_ne : S.d ≠ 0 := pow_ne_zero _ S.m_ne

theorem dvd_K : S.d ^ 3 * S.m ∣ S.m ^ S.K := by
  rw [d, ← pow_mul, ← pow_succ]; exact pow_dvd_pow _ (by have := S.K_ge; omega)

theorem unsc {f : Cub} (h : f.Cong (S.m ^ S.K) (sc S.d S.f₀)) :
    ∃ g, f = sc S.d g ∧ g.Cong S.m S.f₀ := by
  have h' := cong_mono S.dvd_K h
  obtain ⟨g, rfl⟩ := exists_unsc (cong_mono (dvd_mul_right _ _) h')
  exact ⟨g, rfl, cong_unsc S.d_ne h'⟩

theorem irrMod {g : Cub} (h : g.Cong S.m S.f₀) {p : ℕ} (hp : p.Prime) (hpm : p ∣ S.m) :
    IrrMod p g := (S.irr p hp hpm).of_cong (cong_mono hpm h)

theorem noRoot {g : Cub} (h : g.Cong S.m S.f₀) : NoRoot (-g.a) g.b (-g.c) :=
  let ⟨_, hp, hpm⟩ := Nat.exists_prime_and_dvd S.m_one
  (S.irrMod h hp hpm).noRoot

theorem not_def_aux {f : Cub} {p : ℕ} (hp : p ∈ S.A)
    (h : f.Cong (p ^ (S.e + 1)) (auxC (p ^ S.e))) : ¬ Def p (-f.a) f.b (-f.c) := fun hd => by
  have := cong_dsc (cong_mono (dvd_pow_self p (Nat.succ_ne_zero _)) h)
  exact (aux_facts (S.aux p hp).2.1 S.e_pos).2.2.2 (by simpa using dvd_sub hd.dvd_dsc this)

theorem not_def_sc {g : Cub} {p : ℕ} (hp : p ∈ S.A)
    (h : ¬ Def p (-(sc S.d g).a) (sc S.d g).b (-(sc S.d g).c)) : ¬ Def p (-g.a) g.b (-g.c) := by
  intro hd
  -- the discriminant of `sc d g` is `d⁶` times that of `g`
  obtain ⟨r, h1, h2⟩ := hd
  refine h ⟨S.d * r, ?_, ?_⟩
  · rw [show cub (-(sc S.d g).a) (sc S.d g).b (-(sc S.d g).c) (S.d * r) =
      S.d ^ 3 * cub (-g.a) g.b (-g.c) r by simp only [sc, cub]; ring]
    exact h1.mul_left _
  · rw [show 3 * ((S.d : ℤ) * r) ^ 2 + 2 * -(sc S.d g).a * (S.d * r) + (sc S.d g).b =
      S.d ^ 2 * (3 * r ^ 2 + 2 * -g.a * r + g.b) by simp only [sc]; ring]
    exact h2.mul_left _

/-- The properties of the request. -/
structure Fits (R : Req) : Prop where
  d_eq : R.d = S.d
  supp : ∀ q : ℕ, q.Prime → q ∣ R.Mf → q ∣ S.m ∨ q ∈ S.A
  base : ∀ f : Cub, f.Cong R.Mf R.res → f.Cong (S.m ^ S.K) (sc S.d S.f₀)
  aux : ∀ f : Cub, f.Cong R.Mf R.res → ∀ p ∈ S.A, f.Cong (p ^ (S.e + 1)) (auxC (p ^ S.e))

theorem exists_req : ∃ R : Req, S.Fits R := by
  let C := baseCls S.m S.c S.K S.m_ne S.c_pos S.K_ge S.f₀ S.unit
  obtain ⟨C', h1, h2, h3, h4⟩ := C.addMany S.A S.e S.e_pos fun p hp =>
    ⟨(S.aux p hp).1, (S.aux p hp).2.1, fun h =>
      (S.aux p hp).2.2 ((S.aux p hp).1.dvd_of_dvd_pow h)⟩
  obtain ⟨hM, hR, hw, hh⟩ := C'.ne
  have base : ∀ f : Cub, f.Cong C'.M C'.res → f.Cong (S.m ^ S.K) (sc S.d S.f₀) :=
    fun f hf => cong_trans (cong_mono h1 hf) h2
  have aux : ∀ f : Cub, f.Cong C'.M C'.res → ∀ p ∈ S.A,
      f.Cong (p ^ (S.e + 1)) (auxC (p ^ S.e)) :=
    fun f hf p hp => cong_trans (cong_mono (h4 p hp).1 hf) (h4 p hp).2
  have supp : ∀ q : ℕ, q.Prime → q ∣ C'.M → q ∣ S.m ∨ q ∈ S.A :=
    fun q hq hd => (h3 q hq hd).imp_left hq.dvd_of_dvd_pow
  have irr : ∀ f : Cub, f.Cong C'.M C'.res → Irreducible (f.poly ℚ) := fun f hf => by
    obtain ⟨g, rfl, hg⟩ := S.unsc (base f hf)
    rw [poly_eq_pol]; exact (noRoot_sc S.d_ne (S.noRoot hg)).irreducible
  refine ⟨⟨C'.M, C'.res, C'.Dw, C'.Dh, S.d, ⟨hM, hw, hh, S.d_ne⟩, fun p hp hd => ?_,
    fun f hf => ?_, irr, fun f hf L _ _ w hw' hidx => ?_⟩, ⟨rfl, supp, base, aux⟩⟩
  · rcases hp.dvd_mul.1 hd with hd | hd
    · rcases hp.dvd_mul.1 hd with hd | hd
      · exact (hd.mul_right _).trans C'.dw
      · exact (hd.mul_right _).trans C'.dh
    · exact (hp.dvd_of_dvd_pow hd).trans ((dvd_pow_self _ (by have := S.K_ge; omega)).trans h1)
  · obtain ⟨y, hy, hy'⟩ := C'.eh' hf
    obtain ⟨z, hz, hz'⟩ := C'.ew' hf
    exact ⟨y, z, hy, hz, coprime_of_supp hM C'.supp hy', coprime_of_supp hM C'.supp hz'⟩
  · have F := cf_of (irr f hf) hw'
    obtain ⟨g, rfl, hg⟩ := S.unsc (base f hf)
    refine selfDual_sc S.d_ne (S.noRoot hg) F fun p hp => ?_
    rcases supp p (Nat.prime_of_mem_primeFactors hp) (hidx p hp) with h | h
    · exact not_def_of_noRoot (S.irrMod hg (Nat.prime_of_mem_primeFactors hp) h)
    · exact S.not_def_sc h (S.not_def_aux h (aux _ hf p h))

end Spec

/-! ## Roots in the box -/

theorem real_root {X : ℝ} (hX : 1000 ≤ X ^ 2) {f : Cub} (hb : f.InBox X) (x : ℝ)
    (hx : Box.cub (f.a : ℝ) f.b f.c x = 0) : -1 < x ∧ x < 0 := by
  obtain ⟨w, α, β, r⟩ := (Box.InBox.bds hX hb).exists_roots
  rw [r.eq_of_real hX hx]
  constructor <;> linarith [r.w1, r.w2]

/-- A cubic in the box has only one root in its field. -/
theorem root_unique {X : ℝ} (hX : 1000 ≤ X ^ 2) {f : Cub} (hb : f.InBox X) {w : 𝓞 L}
    (F : Cf f L w) {y : L} (hy : cv f y = 0) : y = w := by
  obtain ⟨r, α, β, R⟩ := (Box.InBox.bds hX hb).exists_roots
  have hr : cv f r = 0 := neg_of_cub (by rw [Box.cub_eq_factor R.hA R.hB R.hC]; ring)
  obtain ⟨φ, -⟩ := exists_hom F.deg F.nr F.rtL hr
  apply φ.toRingHom.injective
  change φ y = φ w
  rw [R.eq_of_real hX (cub_of_neg (map_cub_int φ hy)),
    R.eq_of_real hX (cub_of_neg (map_cub_int φ F.rtL))]

end

end CubicSupply.Ob
end
