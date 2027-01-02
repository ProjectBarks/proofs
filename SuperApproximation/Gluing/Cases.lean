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

public import SuperApproximation.Local.Dirs
public import SuperApproximation.Gluing.Section

/-!
# The three cases of the gluing at one component
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_sub)
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

theorem lprod_congr {p : ℕ} [Fact p.Prime] {𝔤 : Shared.LieModel} {Qs : Finset (Comp p 𝔤)}
    {z m : ℤ} (hz : 16 ≤ z) (hle : z ≤ m) {x y x' y' : LV p 𝔤} (hx : Lat Qs z x)
    (hy : Lat Qs z y) (κ : Comp p 𝔤) (m1 : x' κ ∈ κ.lat.F z) (m2 : y' κ ∈ κ.lat.F z)
    (r1 : x' κ - x κ ∈ κ.lat.F m) (r2 : y' κ - y κ ∈ κ.lat.F m) :
    _root_.Calculus.lmul (x' κ) (y' κ) - lprod x y κ ∈ κ.lat.F m :=
  lmul_congr (base16 hz) hle (hx κ).1 (hy κ).1 m1 m2 r1 r2

theorem rzL_mul {X : Cfg M} {Q : Finset X.I} {ζ : ℕ} (hζ : X.na ≤ ζ) (hζT : ζ ≤ X.T)
    {s : X.l.primeFactors} {x y : LV s.1 M.𝔤} (hx : Lat (loc Q s) (dps ζ s) x)
    (hy : Lat (loc Q s) (dps ζ s) y) {g h : gen Ω} (gx : g ∈ dg Q (dp ζ))
    (gy : h ∈ dg Q (dp ζ)) (rx : RzL Q s x g) (ry : RzL Q s y h) :
    RzL Q s (lprod x y) (g * h) := fun κ hκ => by
  rw [lg_mul' ⟨s, κ⟩ (dg_H gx) (dg_H gy)]
  exact lprod_congr (x' := fun κ => _root_.Calculus.Ad.Cfg.lg ⟨s, κ⟩ g) (y' := fun κ => _root_.Calculus.Ad.Cfg.lg ⟨s, κ⟩ h)
    ((sixteen_le (⟨s, κ⟩ : X.I)).trans (dp_mono hζ ⟨s, κ⟩)) (dp_le_mf hζT ⟨s, κ⟩) hx hy κ
    (dg_at (i := ⟨s, κ⟩) gx (mem_loc.1 hκ)) (dg_at (i := ⟨s, κ⟩) gy (mem_loc.1 hκ))
    (rx κ hκ) (ry κ hκ)

/-- One round of gluing. -/
structure Rnd (X : Cfg M) where
  Q : Finset X.I
  /-- The depth over `Q`. -/
  ζ : ℕ
  /-- The tolerance of the carrier test. -/
  k : ℕ
  A : Set (gen Ω)
  B : ℕ
  hF : Fl A B Q (dp ζ) X.S.m
  σ : GSec X Q ζ A B
  hζ : X.na ≤ ζ
  hk : X.na ≤ k
  hT : k + 6 ≤ X.T
  hζT : ζ ≤ X.T

namespace Rnd
variable {X : Cfg M} (R : Rnd X)

/-- The source group. -/
abbrev G : Subgroup (gen Ω) := dg R.Q (dp R.ζ)
/-- Elements trivial on `Q`. -/
abbrev K : Subgroup (gen Ω) := dg R.Q X.S.m

/-- The components of `Q` over the prime of `i`. -/
def Qi (i : X.I) : Finset X.I := R.Q.filter fun j => j.1 = i.1

/-- Elements trivial on `Q` over the prime of `i`. -/
abbrev Ki (i : X.I) : Subgroup (gen Ω) := dg (R.Qi i) X.S.m

/-- The target depth in units. -/
def E : ℕ := R.k + 5

/-- The kernel of the target. -/
def Ni (i : X.I) : Subgroup (gen Ω) := R.Ki i ⊓ dg {i} (dp R.E)

instance (i : X.I) : (R.Ni i).Normal := by unfold Ni; infer_instance

variable {R}

theorem H_of {g : gen Ω} (hg : g ∈ R.G) : g ∈ X.S.H := dg_H hg

theorem E_le (i : X.I) : dp R.E i ≤ mf i := dp_le_mf (by have := R.hT; unfold E; omega) i
theorem a_le_E (i : X.I) : dp X.na i ≤ dp R.E i := dp_mono (by have := R.hk; unfold E; omega) i

theorem mem_Ni {i : X.I} {g : gen Ω} : g ∈ R.Ni i ↔ g ∈ R.Ki i ∧ At i (dp R.E i) g :=
  ⟨fun h => ⟨h.1, dg_at h.2 (mem_singleton_self i)⟩,
    fun h => ⟨h.1, mem_dg (dg_H h.1) fun j hj => by rw [mem_singleton.1 hj]; exact h.2⟩⟩

theorem cg_Ni {i : X.I} {g h : gen Ω} (hg : g ∈ X.S.H) (hh : h ∈ X.S.H)
    (H : h⁻¹ * g ∈ R.Ni i) : Cg i (dp R.E i) g h := (cg_iff hg hh).2 (mem_Ni.1 H).2

variable (R) in
/-- The section has many defects at `i`. -/
def Many (i : X.I) : Prop :=
  Fintype.card (R.σ.Q × R.σ.Q) ≤ 2000 * cnt fun z => ¬ At i (dp R.E i) (R.σ.df z)

variable (R) in
theorem dich (i : X.I) : R.Many i ∨ ∃ u S, R.σ.Near (R.Ki i) (R.Ni i) u S := by
  let r := ∏ p ∈ X.l.primeFactors.erase (_root_.Calculus.Ad.Cfg.pr i), p ^ X.l.factorization p
  have hcop : r.Coprime (_root_.Calculus.Ad.Cfg.pr i ^ mf i) :=
    (coprime_prod_primes (prime i) fun s hs =>
      ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hs), ne_of_mem_erase hs⟩).pow_right _
  refine (R.σ.dich (R.Ki i) (R.Ni i) inf_le_left (dg_le (filter_subset _ _) fun _ _ => le_rfl)
    hcop (fun g hg hK => mem_dg (pow_mem (H_of hg) _) fun j hj => ?_)
    fun g hg hK => mem_Ni.2 ⟨pow_mem hK _, (at_pow (H_of hg) dvd_rfl).le (E_le i)⟩).imp_left
    fun h => h.trans (Nat.mul_le_mul_left _ (cnt_mono fun z hz h' => hz (mem_Ni.2
      ⟨dg_le (filter_subset _ _) (fun _ _ => le_rfl) (R.σ.df_ker z), h'⟩)))
  by_cases e : j.1 = i.1
  · exact dg_at (pow_mem hK _) (mem_filter.2 ⟨hj, e⟩)
  · exact at_pow (H_of hg) (dvd_prod_of_mem (fun p => p ^ X.l.factorization p)
      (mem_erase.2 ⟨fun e' => e (Subtype.ext e'), j.1.2⟩))

/-! ### The local homomorphism -/

variable (R) in
/-- The realization of a local family. -/
def ex (s : X.l.primeFactors) (x : LV s.1 M.𝔤) : gen Ω := rz R.hF (emb s x)

variable (R) in
/-- The local homomorphism induced by `u`. -/
def lf (i : X.I) (u : gen Ω → gen Ω) (x : LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤) : Vc i := _root_.Calculus.Ad.Cfg.lg i (u (R.ex i.1 x))

/-- The deepening and the precision of the linearization. -/
def kk (i : X.I) : ℕ := 2 * t i

theorem kk_eq (i : X.I) : (kk i : ℤ) = dp 2 i := rfl

theorem nums (i : X.I) : 16 ≤ dp X.na i ∧ dp X.na i ≤ dp R.ζ i ∧ dp X.na i ≤ dp (R.k + 1) i ∧
    dp R.E i = dp (R.k + 1) i + kk i + kk i ∧ (kk i : ℤ) = dp 1 i + dp 1 i ∧
    (X.c + 16 : ℤ) ≤ dp 1 i ∧ 1 ≤ kk i := by
  refine ⟨sixteen_le i, dp_mono R.hζ i, dp_mono (R.hk.trans (Nat.le_succ _)) i, ?_, ?_,
    c_le_dp le_rfl i, by have := t_ge i; unfold kk; omega⟩
  · rw [kk_eq, ← dp_add, ← dp_add]; rfl
  · rw [kk_eq, ← dp_add]

variable {i : X.I} {u : gen Ω → gen Ω} {S : Finset R.σ.Q}

theorem ex_spec {x : LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤} (hx : Lat (loc R.Q i.1) (dp R.ζ i) x) :
    R.ex i.1 x ∈ R.G ∧ RzL R.Q i.1 x (R.ex i.1 x) :=
  ⟨(rz_spec R.hF (emb_mem (Q := R.Q) (ζ := R.ζ) hx)).1,
    (rz_spec R.hF (emb_mem (Q := R.Q) (ζ := R.ζ) hx)).2.loc⟩

theorem Ki_of {g h : gen Ω} (hg : g ∈ X.S.H) (hh : h ∈ X.S.H) {x : LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤}
    (h1 : RzL R.Q i.1 x g) (h2 : RzL R.Q i.1 x h) : h⁻¹ * g ∈ R.Ki i :=
  dg_of_cg hg hh fun j hj => by
    obtain ⟨hj, e⟩ := mem_filter.1 hj
    obtain ⟨s, κ⟩ := j
    change s = i.1 at e
    subst e
    exact F_trans (h1 κ (mem_loc.2 hj)) (F_symm (h2 κ (mem_loc.2 hj)))

variable (N : R.σ.Near (R.Ki i) (R.Ni i) u S)
include N

theorem uH {g : gen Ω} (hg : g ∈ R.G) : u g ∈ X.S.H := H_of (N.mem g hg)

theorem u_mul {g h : gen Ω} (hg : g ∈ R.G) (hh : h ∈ R.G) :
    _root_.Calculus.Ad.Cfg.lg i (u (g * h)) - _root_.Calculus.lmul (_root_.Calculus.Ad.Cfg.lg i (u g)) (_root_.Calculus.Ad.Cfg.lg i (u h)) ∈ (cp i).lat.F (dp R.E i) := by
  rw [← lg_mul' i (uH N hg) (uH N hh)]
  exact cg_Ni (uH N (mul_mem hg hh)) (mul_mem (uH N hg) (uH N hh)) (N.mul g hg h hh)

theorem u_congr {g h : gen Ω} (hg : g ∈ R.G) (hh : h ∈ R.G) (H : h⁻¹ * g ∈ R.Ki i) :
    Cg i (dp R.E i) (u g) (u h) := by
  have hd : h⁻¹ * g ∈ R.G := mul_mem (inv_mem hh) hg
  have h1 := u_mul N hh hd
  rw [mul_inv_cancel_left] at h1
  have h2 := (mem_Ni.1 (N.ker _ hd H)).2
  have hb := base16 (κ := cp i) (sixteen_le i)
  have h3 := Calculus.LieLat.lmul_congr_right hb (a_le_E i) (lg_mem' (uH N hh) i) (zero_mem _)
    (lg_mem' (uH N hd) i) (by rwa [sub_zero])
  rw [Calculus.lmul_zero (Sys.dp_lg (S := X.S) (uH N hh))] at h3
  exact F_trans h1 h3

theorem lf_spec {x : LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤} (hx : Lat (loc R.Q i.1) (dp R.ζ i) x) {g : gen Ω}
    (hg : g ∈ R.G) (hr : RzL R.Q i.1 x g) :
    _root_.Calculus.Ad.Cfg.lg i (u g) - R.lf i u x ∈ (cp i).lat.F (dp R.E i) :=
  u_congr N hg (ex_spec hx).1 (Ki_of (H_of hg) (H_of (ex_spec hx).1) hr (ex_spec hx).2)

theorem lhom : LHom (loc R.Q i.1) (cp i) (dp R.ζ i) (dp X.na i) (dp R.E i) (R.lf i u) where
  hz := (sixteen_le i).trans (dp_mono R.hζ i)
  ha := sixteen_le i
  haE := a_le_E i
  mem x hx := lg_mem' (uH N (ex_spec hx).1) i
  mul x y hx hy := by
    have hz : 16 ≤ dp R.ζ i := (sixteen_le i).trans (dp_mono R.hζ i)
    obtain ⟨gx, rx⟩ := ex_spec hx
    obtain ⟨gy, ry⟩ := ex_spec hy
    have h1 := lf_spec N (hx.prod hz hy) (mul_mem gx gy) (rzL_mul R.hζ R.hζT hx hy gx gy rx ry)
    have h2 := u_mul N gx gy
    exact F_trans (F_symm h1) h2


/-! ### The second case -/

variable (R) in
/-- The homomorphism is deep. -/
def Deep (i : X.I) (u : gen Ω → gen Ω) : Prop := ∀ g ∈ R.G, At i (dp (R.k + 1) i) (u g)

variable (R) in
/-- The seed of the second case. -/
def y2 (g : gen Ω) (x : R.σ.Q) : gen Ω := g * (R.σ.two x g)⁻¹

theorem case2 (hd : R.Deep i u) {g : gen Ω} (hg : g ∈ R.G) (hok : (Test.car i).Ok R.k g) :
    Quarter fun x => ¬ At i (dp (R.E + 1) i) (R.y2 g x) := by
  refine quarter_both N.card (R.σ.π g) (R.σ.π g) fun x hx _ H => ?_
  have h2 := H_of (R.σ.two_mem x g)
  have h3 : At i (dp (R.k + 1) i) (R.σ.two x g) :=
    ((cg_Ni (uH N hg) h2 (N.two g hg x hx)).le (dp_mono (by unfold E; omega) i)).symm.at
      (hd g hg)
  have h4 : At i (dp (R.k + 1) i) (R.y2 g x) := At.le H (dp_mono (by unfold E; omega) i)
  have := h4.mul (g := R.y2 g x) (mul_mem (H_of hg) (inv_mem h2)) h2 h3
  rw [y2, inv_mul_cancel_right] at this
  exact Test.not_mem_of_car (H_of hg) hok this

/-! ### The third case -/

variable (R) in
/-- The seed of the third case. -/
def y3 (γ h₀ : gen Ω) (x : R.σ.Q) : gen Ω :=
  γ * R.σ.two x h₀ * γ⁻¹ * (R.σ.two x (γ * h₀ * γ⁻¹))⁻¹

/-- Data for the third case. -/
structure C3 (i : X.I) (R : Rnd X) where
  x₀ : LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤
  hx₀ : Lat (loc R.Q i.1) (dp R.ζ i) x₀
  τ : Test i
  spec : ∀ γ h₀, τ.Ok 1 γ → h₀ ∈ R.G → RzL R.Q i.1 x₀ h₀ →
    Quarter fun x => ¬ At i (dp (R.E + 1) i) (R.y3 γ h₀ x)

theorem case3 (hi : i ∉ R.Q) : R.Deep i u ∨ Nonempty (C3 i R) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := nums (R := R) i
  rcases (lhom N).classify (kk i) (by omega) (by omega) n7 n3 n4.ge with hd | ⟨s, T, x₀, s1, s2, hx, hT0, hT⟩
  · exact Or.inl fun g hg => F_of_sub (F_le (lf_spec N (rd_lat i.1 hg) hg (rd_rzL _ _ _))
      (by omega)) (hd _ (rd_lat i.1 hg))
  right
  have hx' : Lat (loc R.Q i.1) (dp R.ζ i) x₀ := hx.mono (by omega)
  have hc : cp i ∉ loc R.Q i.1 := fun h => hi (mem_loc.1 h)
  have hV := Comp.F_V (hT x₀ hx).1
  refine ⟨⟨x₀, hx', ⟨mism T x₀, 0, s + X.c + 1, ⟨sc X.c (cp i).e, sc_mem_sub (cp i).e_env _,
    dp_sc' ((gd i).e _) (by omega), fun h => ?_⟩, false⟩, fun γ h₀ hok hh hr => ?_⟩⟩
  · rw [mism_wit hc hx (hT x₀ hx).1] at h
    exact Comp.not_dp_of_not_F hV hT0 (dp_of_sc h (by omega))
  have h1 := Test.ok_of rfl hok
  change ¬ Dp (s + X.c + 1 + dp 1 i) (mism T x₀ (gP (_root_.Calculus.Ad.Cfg.pr i) M γ) - 0) at h1
  rw [sub_zero, mism_apply] at h1
  have hh' : γ * h₀ * γ⁻¹ ∈ R.G := conj_mem_deep γ hh
  have hx1 : Lat (loc R.Q i.1) (dp R.ζ i + kk i) (lact (gP (_root_.Calculus.Ad.Cfg.pr i) M γ) x₀) := fun κ =>
    ⟨conj_F γ ⟨i.1, κ⟩ (hx κ).1, fun h => by rw [lact, (hx κ).2 h, apq_zero']⟩
  have hr1 : RzL R.Q i.1 (lact (gP (_root_.Calculus.Ad.Cfg.pr i) M γ) x₀) (γ * h₀ * γ⁻¹) := fun κ hκ => by
    rw [lg_conj γ (H_of hh) ⟨i.1, κ⟩, lact, ← apq_sub']
    exact conj_F γ ⟨i.1, κ⟩ (hr κ hκ)
  refine quarter_both N.card (R.σ.π h₀) (R.σ.π (γ * h₀ * γ⁻¹)) fun x a1 a2 H => h1 ?_
  have hsE : s + kk i ≤ dp R.E i := by omega
  have key : ∀ {g x'}, ∀ y, g ∈ R.G → Lat (loc R.Q i.1) (dp R.ζ i + kk i) x' →
      RzL R.Q i.1 x' g → Both S (R.σ.π g) y →
      _root_.Calculus.Ad.Cfg.lg i (R.σ.two y g) - T x' ∈ (cp i).lat.F (s + kk i) := fun {g x'} y hg hx' hr hy =>
    F_trans (F_le (F_trans (cg_Ni (uH N hg) (H_of (R.σ.two_mem y g)) (N.two g hg y hy)).symm
      (lf_spec N (hx'.mono (by omega)) hg hr)) hsE) (F_symm (hT x' hx').2)
  have b1 := key x hh hx hr a1
  have b2 := key x hh' hx1 hr1 a2
  have t1 := H_of (R.σ.two_mem x h₀)
  have t2 := H_of (R.σ.two_mem x (γ * h₀ * γ⁻¹))
  have t3 := conj_mem γ t1
  have hs16 : 16 ≤ s := by omega
  have b3 := conj_F γ i b1
  rw [apq_sub', ← lg_conj γ t1] at b3
  have c1 := conj_F γ i (hT x₀ hx).1
  have c2 := (hT _ hx1).1
  have d1 := F_of_sub (F_le b3 (by omega)) c1
  have d2 := F_of_sub (F_le b2 (by omega)) c2
  have e1 := lmul_sub (base16 hs16) (base16 hs16) d1 (neg_mem d2)
  rw [← lg_inv' i t2, ← lg_mul' i t3 (inv_mem t2), lg_inv' i t2] at e1
  have e2 : _root_.Calculus.Ad.Cfg.lg i (γ * R.σ.two x h₀ * γ⁻¹ * (R.σ.two x (γ * h₀ * γ⁻¹))⁻¹) ∈
      (cp i).lat.F (s + kk i) :=

    F_le H ((hsE).trans (dp_mono (Nat.le_succ _) i))
  have e3 : apq (_root_.Calculus.Ad.Cfg.pr i) M.𝔤 (gP (_root_.Calculus.Ad.Cfg.pr i) M γ) (T x₀) - T (lact (gP (_root_.Calculus.Ad.Cfg.pr i) M γ) x₀) ∈
      (cp i).lat.F (s + kk i) := by
    convert sub_mem (add_mem (sub_mem e2 (F_le e1 (j := s + kk i) (by rw [Comp.ω_eq]; omega)))
      b2) b3 using 1
    abel
  exact (Comp.F_dp e3).mono (by omega)

end Rnd

end

end StrongApprox.Gl
