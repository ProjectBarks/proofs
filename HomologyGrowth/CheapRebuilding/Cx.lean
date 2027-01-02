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

public import HomologyGrowth.CheapRebuilding.Cone

@[expose] public section

/-!
# Equivariant complexes of permutation modules
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1000000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

variable {B C D : Type}

/-- Homogeneous chains of degree `r`. -/
abbrev Hm {B : Type} (deg : B → ℕ) (r : ℕ) (c : Ch B) : Prop := Supp (fun b => deg b = r) c

theorem hm_bs (deg : B → ℕ) (b : B) : Hm deg (deg b) (bs b) :=
  Supp.single (p := fun c => deg c = deg b) rfl 1

theorem Hm.low {deg : B → ℕ} {r k : ℕ} {c : Ch B} (h : Hm deg r c) (hk : r < k) : Low deg k c :=
  Supp.mono h fun _ e => e ▸ hk

theorem Hm.cast {deg : B → ℕ} {r s : ℕ} {c : Ch B} (h : Hm deg r c) (e : r = s) : Hm deg s c :=
  e ▸ h

/-- Component of degree `r`. -/
def cp (deg : B → ℕ) (r : ℕ) : Mp B B := pr fun b => deg b = r

theorem hm_cp (deg : B → ℕ) (r : ℕ) (c : Ch B) : Hm deg r (cp deg r c) := supp_pr _ _

theorem Hm.cp_eq {deg : B → ℕ} {r : ℕ} {c : Ch B} (h : Hm deg r c) : cp deg r c = c :=
  Supp.pr_eq h

theorem Hm.cp_ne {deg : B → ℕ} {r s : ℕ} {c : Ch B} (h : Hm deg r c) (e : r ≠ s) :
    cp deg s c = 0 :=
  Supp.eq_zero (Supp.restrict (p := fun b => deg b = s) h |> fun h' => Supp.and h' (supp_pr _ _))
    fun _ hh => e (hh.1.symm.trans hh.2)

theorem Sh.hm {deg : B → ℕ} {deg' : C → ℕ} {s t r r' : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f)
    {c : Ch B} (hc : Hm deg r c) (e : r' + t = r + s := by omega) : Hm deg' r' (f c) :=
  hf.homog hc e

theorem IsCx.hm {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) {r : ℕ} {c : Ch B}
    (hc : Hm deg (r + 1) c) : Hm deg r (d c) := h.sh.hm hc

theorem IsCx.hm0 {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) {c : Ch B}
    (hc : Hm deg 0 c) : d c = 0 :=
  (Gr.supp h.sh (p := (· = 0)) (q := fun _ => False) hc fun _ _ _ _ => by omega).eq_zero
    fun _ h => h

theorem IsCx.cp {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) (r : ℕ) (c : Ch B) :
    cp deg r (d c) = d (cp deg (r + 1) c) := h.sh.comm_pr (by omega) c

theorem sh_of {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f : Mp B C}
    (h : ∀ b, ∃ r, r + t = deg b + s ∧ Hm deg' r (f (bs b))) : Sh deg deg' s t f := fun b => by
  obtain ⟨r, e, hr⟩ := h b
  exact Supp.mono hr fun _ h => by omega

theorem isCx_of {deg : B → ℕ} {d : Mp B B}
    (h : ∀ b, (deg b = 0 → d (bs b) = 0) ∧ ∀ r, deg b = r + 1 → Hm deg r (d (bs b)))
    (sq : ∀ b, d (d (bs b)) = 0) : IsCx deg d where
  sh b := by
    rcases e : deg b with _ | r
    · rw [(h b).1 e]; exact Supp.zero
    · exact Supp.mono ((h b).2 r e) fun _ h => by omega
  sq c := by
    have : d ∘ₗ d = 0 := mp_ext sq
    exact LinearMap.congr_fun this c

/-! ### Actions -/

/-- A (bundled) left action of `G` on `B`. -/
structure Act (G B : Type) [Group G] where
  sm : G → B → B
  one : ∀ b, sm 1 b = b
  mul : ∀ g h b, sm (g * h) b = sm g (sm h b)

variable {G : Type} [Group G]

namespace Act
variable (A : Act G B)

def of (G B : Type) [Group G] [MulAction G B] : Act G B := ⟨(· • ·), one_smul G, mul_smul⟩

/-- Left multiplication on `G × I`. -/
def free (G I : Type) [Group G] : Act G (G × I) :=
  ⟨fun g x => (g * x.1, x.2), fun x => by simp, fun g h x => by simp [mul_assoc]⟩

/-- The induced action on chains. -/
def L (g : G) : Mp B B := push (A.sm g)

@[simp] theorem L_single (g : G) (b : B) (a : ℤ) : A.L g (single b a) = single (A.sm g b) a :=
  push_single ..
@[simp] theorem L_one (c : Ch B) : A.L 1 c = c := by
  have : A.L 1 = LinearMap.id := mp_ext fun b => by simp [A.one]
  rw [this]; rfl
theorem L_mul (g h : G) (c : Ch B) : A.L (g * h) c = A.L g (A.L h c) := by
  have : A.L (g * h) = A.L g ∘ₗ A.L h := mp_ext fun b => by simp [A.mul]
  rw [this]; rfl
@[simp] theorem L_inv (g : G) (c : Ch B) : A.L g (A.L g⁻¹ c) = c := by
  rw [← L_mul, mul_inv_cancel, L_one]
@[simp] theorem L_inv' (g : G) (c : Ch B) : A.L g⁻¹ (A.L g c) = c := by
  rw [← L_mul, inv_mul_cancel, L_one]
@[simp] theorem sm_inv (g : G) (b : B) : A.sm g (A.sm g⁻¹ b) = b := by
  rw [← A.mul, mul_inv_cancel, A.one]
@[simp] theorem sm_inv' (g : G) (b : B) : A.sm g⁻¹ (A.sm g b) = b := by
  rw [← A.mul, inv_mul_cancel, A.one]

/-- The stabilizer of a point. -/
def stab (b : B) : Subgroup G where
  carrier := {g | A.sm g b = b}
  one_mem' := A.one b
  mul_mem' {g h} hg hh := by
    change A.sm (g * h) b = b
    rw [A.mul, show A.sm h b = b from hh]; exact hg
  inv_mem' {g} hg := by
    change A.sm g⁻¹ b = b
    conv_lhs => rw [← show A.sm g b = b from hg]
    exact A.sm_inv' g b

theorem mem_stab {b : B} {g : G} : g ∈ A.stab b ↔ A.sm g b = b := Iff.rfl

def setoid : Setoid B := ⟨fun a b => ∃ g, A.sm g a = b, fun a => ⟨1, A.one a⟩,
  fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, sm_inv']⟩, fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [A.mul, h, h']⟩⟩

/-- Orbits. -/
def Orb : Type := Quotient A.setoid
def orb (b : B) : A.Orb := Quotient.mk A.setoid b
def out (o : A.Orb) : B := Quotient.out o
@[simp] theorem orb_out (o : A.Orb) : A.orb (A.out o) = o := Quotient.out_eq o
@[simp] theorem orb_sm (g : G) (b : B) : A.orb (A.sm g b) = A.orb b :=
  (Quotient.sound (s := A.setoid) ⟨g, rfl⟩).symm
theorem orb_eq {a b : B} : A.orb a = A.orb b ↔ ∃ g, A.sm g a = b := Quotient.eq (r := A.setoid)

/-- A chosen translate carrying the representative of the orbit of `b` to `b`. -/
def tr (b : B) : G := Classical.epsilon fun g => A.sm g (A.out (A.orb b)) = b
theorem sm_tr (b : B) : A.sm (A.tr b) (A.out (A.orb b)) = b :=
  Classical.epsilon_spec (p := fun g => A.sm g (A.out (A.orb b)) = b) (A.orb_eq.1 (A.orb_out _))

end Act

/-- Equivariance. -/
def Eqv (A : Act G B) (A' : Act G C) (f : Mp B C) : Prop := ∀ g c, f (A.L g c) = A'.L g (f c)

theorem eqv_of {A : Act G B} {A' : Act G C} {f : Mp B C}
    (h : ∀ g b, f (bs (A.sm g b)) = A'.L g (f (bs b))) : Eqv A A' f := fun g c => by
  have : f ∘ₗ A.L g = A'.L g ∘ₗ f := mp_ext fun b => by simpa using h g b
  exact LinearMap.congr_fun this c

theorem Eqv.bs {A : Act G B} {A' : Act G C} {f : Mp B C} (hf : Eqv A A' f) (g : G) (b : B) :
    f (bs (A.sm g b)) = A'.L g (f (bs b)) := by rw [← hf, Act.L_single]

theorem Eqv.comp {A : Act G B} {A' : Act G C} {A'' : Act G D} {f : Mp B C} {g : Mp C D}
    (hg : Eqv A' A'' g) (hf : Eqv A A' f) : Eqv A A'' (g ∘ₗ f) := fun x c => by
  simp only [LinearMap.comp_apply]; rw [hf, hg]
theorem Eqv.add {A : Act G B} {A' : Act G C} {f g : Mp B C} (hf : Eqv A A' f) (hg : Eqv A A' g) :
    Eqv A A' (f + g) := fun x c => by simp [hf x c, hg x c]
theorem Eqv.sub {A : Act G B} {A' : Act G C} {f g : Mp B C} (hf : Eqv A A' f) (hg : Eqv A A' g) :
    Eqv A A' (f - g) := fun x c => by simp [hf x c, hg x c]
theorem Eqv.neg {A : Act G B} {A' : Act G C} {f : Mp B C} (hf : Eqv A A' f) :
    Eqv A A' (-f) := fun x c => by simp [hf x c]
theorem eqv_zero {A : Act G B} {A' : Act G C} : Eqv A A' 0 := fun x c => by simp
theorem eqv_id {A : Act G B} : Eqv A A LinearMap.id := fun x c => rfl
theorem eqv_push {A : Act G B} {A' : Act G C} (e : B → C)
    (h : ∀ g b, e (A.sm g b) = A'.sm g (e b)) : Eqv A A' (push e) :=
  eqv_of fun g b => by simp [h]

/-! ### Equivariant complexes -/

/-- Raw data of an augmented complex of permutation `G`-modules. Degree `0` carries the
augmentation; degree `r + 1` is homological degree `r`. -/
structure Cx (G : Type) [Group G] where
  B : Type
  A : Act G B
  deg : B → ℕ
  d : Mp B B

namespace Cx
section
variable (X Y : Cx G)

structure Good : Prop where
  cx : IsCx X.deg X.d
  inv : ∀ g b, X.deg (X.A.sm g b) = X.deg b
  eqv : Eqv X.A X.A X.d

abbrev Hm (r : ℕ) (c : Ch X.B) : Prop := CheapRebuilding.Hm X.deg r c

end
section
variable {X Y Z : Cx G}

theorem Good.hm_L (hX : X.Good) {r : ℕ} {c : Ch X.B} (g : G) (h : X.Hm r c) :
    X.Hm r (X.A.L g c) := supp_push _ h fun b hb => (hX.inv g b).trans hb

theorem Good.sh_L (hX : X.Good) (g : G) : Sh X.deg X.deg 0 0 (X.A.L g) :=
  sh_of fun b => ⟨_, rfl, by rw [Act.L_single, ← hX.inv g b]; exact hm_bs _ _⟩

end
section
variable (X Y : Cx G)

/-- Cycles of degree `r` bound in degree `r + 1`. -/
def ExAt (r : ℕ) : Prop := ∀ z, X.Hm r z → X.d z = 0 → ∃ c, X.Hm (r + 1) c ∧ X.d c = z

/-- Exactness in degrees `< k`. -/
def Ex (k : ℕ) : Prop := ∀ r < k, X.ExAt r

/-- The action is free in positive degrees. -/
def Free : Prop := ∀ b, X.deg b ≠ 0 → ∀ g, X.A.sm g b = b → g = 1

/-- Finitely many orbits. -/
def Fin' : Prop := Finite X.A.Orb

/-- All cells have degree `≤ n`. -/
def Top (n : ℕ) : Prop := ∀ b, X.deg b ≤ n

/-- An equivariant chain map, valid in degrees `≤ n`. -/
structure Map (n : ℕ) (f : Mp X.B Y.B) : Prop where
  eqv : Eqv X.A Y.A f
  sh : Sh X.deg Y.deg 0 0 f
  comm : ∀ c, Low X.deg (n + 1) c → Y.d (f c) = f (X.d c)

end
variable {X Y Z : Cx G}

theorem Map.mono {n m : ℕ} {f : Mp X.B Y.B} (h : X.Map Y n f) (e : m ≤ n) : X.Map Y m f :=
  ⟨h.eqv, h.sh, fun c hc => h.comm c (hc.mono (by omega))⟩

theorem Map.comp {n : ℕ} {f : Mp X.B Y.B} {g : Mp Y.B Z.B} (hg : Y.Map Z n g)
    (hf : X.Map Y n f) : X.Map Z n (g ∘ₗ f) :=
  ⟨hg.eqv.comp hf.eqv, fun b => (hf.sh b).map g fun c hc => (hg.sh c).mono fun _ h => by omega, fun c hc => by
      simp only [LinearMap.comp_apply]
      rw [hg.comm _ (hf.sh.filt.low hc fun _ _ => by omega), hf.comm c hc]⟩

theorem map_id (n : ℕ) : X.Map X n LinearMap.id :=
  ⟨eqv_id, sh_of fun b => ⟨_, rfl, hm_bs _ b⟩, fun _ _ => rfl⟩

theorem Map.comm_hm {n r : ℕ} {f : Mp X.B Y.B} (h : X.Map Y n f) {c : Ch X.B} (hc : X.Hm r c)
    (hr : r ≤ n) : Y.d (f c) = f (X.d c) := h.comm c (hc.low (by omega))

theorem sh_comp {deg : B → ℕ} {deg' : C → ℕ} {deg'' : D → ℕ} {s t s' t' : ℕ} {f : Mp B C}
    {g : Mp C D} (hg : Sh deg' deg'' s' t' g) (hf : Sh deg deg' s t f) :
    Sh deg deg'' (s + s') (t + t') (g ∘ₗ f) := fun b =>
  (hf b).map g fun c hc => (hg c).mono fun _ h => by omega

/-! ### Equivariant extension from orbit representatives -/

variable (X) in
/-- Equivariant extension of values prescribed on orbit representatives. -/
def ext (v : X.B → Ch Y.B) : Mp X.B Y.B :=
  lin fun b => Y.A.L (X.A.tr b) (v (X.A.out (X.A.orb b)))

theorem ext_bs (v : X.B → Ch Y.B) (b : X.B) :
    X.ext v (bs b) = Y.A.L (X.A.tr b) (v (X.A.out (X.A.orb b))) := by
  simp [ext]

/-- The value `v b` is fixed by the stabilizer of `b`, for every representative `b`. -/
def Adm (v : X.B → Ch Y.B) : Prop :=
  ∀ o : X.A.Orb, ∀ g, X.A.sm g (X.A.out o) = X.A.out o → Y.A.L g (v (X.A.out o)) = v (X.A.out o)

theorem Adm.congr {v : X.B → Ch Y.B} (hv : Adm v) (o : X.A.Orb) {g h : G}
    (e : X.A.sm g (X.A.out o) = X.A.sm h (X.A.out o)) :
    Y.A.L g (v (X.A.out o)) = Y.A.L h (v (X.A.out o)) := by
  have := hv o (h⁻¹ * g) (by rw [X.A.mul, e, X.A.sm_inv'])
  rw [Act.L_mul] at this
  conv_rhs => rw [← this]
  rw [Act.L_inv]

theorem Adm.ext_sm {v : X.B → Ch Y.B} (hv : Adm v) (o : X.A.Orb) (g : G) :
    X.ext v (bs (X.A.sm g (X.A.out o))) = Y.A.L g (v (X.A.out o)) := by
  rw [ext_bs]
  have h1 := X.A.sm_tr (X.A.sm g (X.A.out o))
  generalize X.A.tr _ = t at h1
  rw [Act.orb_sm, Act.orb_out] at h1 ⊢
  exact hv.congr o h1

theorem Adm.ext_out {v : X.B → Ch Y.B} (hv : Adm v) (o : X.A.Orb) :
    X.ext v (bs (X.A.out o)) = v (X.A.out o) := by
  simpa [X.A.one] using hv.ext_sm o 1

theorem exists_sm_out (b : X.B) : ∃ o g, b = X.A.sm g (X.A.out o) :=
  ⟨_, _, (X.A.sm_tr b).symm⟩

theorem Adm.eqv {v : X.B → Ch Y.B} (hv : Adm v) : Eqv X.A Y.A (X.ext v) := eqv_of fun h b => by
  obtain ⟨o, g, rfl⟩ := exists_sm_out b
  rw [← X.A.mul, hv.ext_sm, hv.ext_sm, Act.L_mul]

theorem Good.deg_out (hX : X.Good) (b : X.B) : X.deg (X.A.out (X.A.orb b)) = X.deg b := by
  conv_rhs => rw [← X.A.sm_tr b]
  rw [hX.inv]

theorem ext_gr (hX : X.Good) (hY : Y.Good) {v : X.B → Ch Y.B} {R : ℕ → ℕ → Prop}
    (h : ∀ o, Supp (fun c => R (X.deg (X.A.out o)) (Y.deg c)) (v (X.A.out o))) :
    Gr X.deg Y.deg R (X.ext v) := fun b => by
  rw [ext_bs, ← hX.deg_out b]
  exact supp_push _ (h _) fun c hc => by rwa [hY.inv]

/-- Equivariant maps agreeing on representatives of orbits satisfying `p` agree. -/
theorem eqv_congr {f g : Mp X.B Y.B} (hf : Eqv X.A Y.A f) (hg : Eqv X.A Y.A g) {p : X.B → Prop}
    (h : ∀ o, p (X.A.out o) → f (bs (X.A.out o)) = g (bs (X.A.out o)))
    (hp : ∀ g b, p (X.A.sm g b) → p b) {c : Ch X.B} (hc : Supp p c) : f c = g c :=
  hc.congr f g fun b hb => by
    obtain ⟨o, t, rfl⟩ := exists_sm_out b
    rw [hf.bs, hg.bs, h o (hp t _ hb)]

theorem Adm.of_free (hF : X.Free) {v : X.B → Ch Y.B}
    (h0 : ∀ b, X.deg b = 0 → ∀ g, Y.A.L g (v b) = v b) : Adm v := fun o g hg => by
  by_cases e : X.deg (X.A.out o) = 0
  · exact h0 _ e g
  · rw [hF _ e g hg, Act.L_one]

/-! ### Degreewise recursion -/

/-- Recursion over degrees: the value at `b` depends on the map built on lower degrees. -/
def recu (step : Mp X.B Y.B → X.B → Ch Y.B) : ℕ → Mp X.B Y.B
  | 0 => 0
  | n + 1 => X.ext fun b => if X.deg b = n then step (recu step n) b else recu step n (bs b)

theorem recu_spec (hX : X.Good) (step : Mp X.B Y.B → X.B → Ch Y.B) (n : ℕ)
    (hadm : ∀ f o, X.deg (X.A.out o) < n → ∀ g, X.A.sm g (X.A.out o) = X.A.out o →
      Y.A.L g (step f (X.A.out o)) = step f (X.A.out o)) :
    ∀ m ≤ n, Eqv X.A Y.A (recu step m) ∧
      (∀ o, m ≤ X.deg (X.A.out o) → recu step m (bs (X.A.out o)) = 0) ∧
      ∀ o, X.deg (X.A.out o) < m → ∃ f : Mp X.B Y.B,
        recu step m (bs (X.A.out o)) = step f (X.A.out o) ∧
        ∀ c, Low X.deg (X.deg (X.A.out o)) c → f c = recu step m c := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨eqv_zero, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨e0, z0, s0⟩ := ih (by omega)
    set v : X.B → Ch Y.B := fun b => if X.deg b = m then step (recu step m) b else recu step m (bs b)
      with hvdef
    have hv : Adm v := fun o g hg => by
      simp only [hvdef]
      split_ifs with e
      · exact hadm _ o (by omega) g hg
      · rw [← e0, Act.L_single, hg]
    have hr : recu step (m + 1) = X.ext v := rfl
    have agree : ∀ c, Low X.deg m c → recu step m c = recu step (m + 1) c := fun c hc =>
      eqv_congr e0 hv.eqv (fun o ho => by rw [hv.ext_out]; simp [hvdef, Nat.ne_of_lt ho])
        (fun g b h => by rwa [hX.inv] at h) hc
    refine ⟨hv.eqv, fun o ho => ?_, fun o ho => ?_⟩
    · rw [hr, hv.ext_out]; simp only [hvdef]; rw [ite_eq_right (by omega)]; exact z0 o (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | ho
      · obtain ⟨f, h1, h2⟩ := s0 o ho
        refine ⟨f, ?_, fun c hc => (h2 c hc).trans (agree c (hc.mono ho.le))⟩
        rw [← h1, agree _ (low_bs ho)]
      · refine ⟨recu step m, ?_, fun c hc => agree c (ho ▸ hc)⟩
        rw [hr, hv.ext_out]; simp [hvdef, ho]

/-- A chosen element satisfying `P`, or `0`. -/
def pick (P : Ch B → Prop) : Ch B := Classical.epsilon P

theorem pick_spec {P : Ch B → Prop} (h : ∃ c, P c) : P (pick P) := Classical.epsilon_spec h

/-! ### Lifting -/

/-- `q : Y → Z` is a fibration up to degree `n`: surjective in degrees `≤ n` with kernel
exact in degrees `< n`. -/
structure Fib (Y Z : Cx G) (n : ℕ) (q : Mp Y.B Z.B) : Prop where
  map : Y.Map Z n q
  surj : ∀ r ≤ n, ∀ x, Z.Hm r x → ∃ y, Y.Hm r y ∧ q y = x
  ker : ∀ r < n, ∀ z, Y.Hm r z → Y.d z = 0 → q z = 0 →
    ∃ c, Y.Hm (r + 1) c ∧ Y.d c = z ∧ q c = 0

theorem Fib.mono {n m : ℕ} {q : Mp Y.B Z.B} (h : Fib Y Z n q) (e : m ≤ n) : Fib Y Z m q :=
  ⟨h.map.mono e, fun r hr => h.surj r (by omega), fun r hr => h.ker r (by omega)⟩

/-- A fibration that is surjective only in degrees `≤ m`. -/
structure PFib (Y Z : Cx G) (m n : ℕ) (q : Mp Y.B Z.B) : Prop where
  map : Y.Map Z n q
  surj : ∀ r ≤ n, r ≤ m → ∀ x, Z.Hm r x → ∃ y, Y.Hm r y ∧ q y = x
  ker : ∀ r < n, ∀ z, Y.Hm r z → Y.d z = 0 → q z = 0 →
    ∃ c, Y.Hm (r + 1) c ∧ Y.d c = z ∧ q c = 0

/-- Relative filling. -/
theorem PFib.fill {m n r : ℕ} {q : Mp Y.B Z.B} (h : PFib Y Z m n q) (hY : Y.Good) (hr : r ≤ n)
    {w : Ch Y.B} {x : Ch Z.B} (hw : (r = 0 → w = 0) ∧ ∀ s, r = s + 1 → Y.Hm s w)
    (hdw : Y.d w = 0) (hx : Z.Hm r x) (hq : q w = Z.d x) (hm : m < r → x = 0) :
    ∃ y, Y.Hm r y ∧ Y.d y = w ∧ q y = x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, Y.Hm r y ∧ q y = x := by
    by_cases e : r ≤ m
    · exact h.surj r hr e x hx
    · exact ⟨0, Supp.zero, by rw [hm (by omega), map_zero]⟩
  rcases r with _ | s
  · exact ⟨y, hy, by rw [hw.1 rfl, hY.cx.hm0 hy], rfl⟩
  · have hw' := hw.2 s rfl
    rw [h.map.comm_hm hy hr] at hq
    obtain ⟨c, hc, hdc, hqc⟩ := h.ker s (by omega) (w - Y.d y) (hw'.sub (hY.cx.hm hy))
      (by rw [map_sub, hdw, hY.cx.sq, sub_zero]) (by rw [map_sub, hq, sub_self])
    exact ⟨y + c, hy.add hc, by rw [map_add, hdc]; abel, by rw [map_add, hqc, add_zero]⟩

/-- **Lifting lemma.** A chain map from a free complex lifts strictly through a fibration,
with prescribed values `v0` in degree `0`. -/
theorem exists_liftG (base : Prop) (hX : X.Good) (hY : Y.Good) (hZ : Z.Good)
    (hF : ∀ b, ¬ (base ∧ X.deg b = 0) → ∀ g, X.A.sm g b = b → g = 1) {n : ℕ}
    {m' : ℕ} {q : Mp Y.B Z.B} (hq : PFib Y Z m' n q) {φ : Mp X.B Z.B} (hφ : X.Map Z n φ)
    (hm' : ∀ b, m' < X.deg b → X.deg b ≤ n → φ (bs b) = 0)
    (v0 : X.B → Ch Y.B)
    (h0 : ∀ o, (base ∧ X.deg (X.A.out o) = 0) → Y.Hm 0 (v0 (X.A.out o)) ∧
      q (v0 (X.A.out o)) = φ (bs (X.A.out o)) ∧
      ∀ g, Y.A.L g (v0 (X.A.out o)) = v0 (X.A.out o)) :
    ∃ f, X.Map Y n f ∧ (∀ c, Low X.deg (n + 1) c → q (f c) = φ c) ∧
      ∀ o, (base ∧ X.deg (X.A.out o) = 0) → f (bs (X.A.out o)) = v0 (X.A.out o) := by
  let P : Mp X.B Y.B → X.B → Ch Y.B → Prop := fun f b y =>
    Y.Hm (X.deg b) y ∧ Y.d y = f (X.d (bs b)) ∧ q y = φ (bs b)
  let step : Mp X.B Y.B → X.B → Ch Y.B := fun f b => if base ∧ X.deg b = 0 then v0 b else pick (P f b)
  obtain ⟨e, -, s⟩ := recu_spec hX step (n + 1)
    (fun f o ho g hg => by
      simp only [step]; split_ifs with h
      · exact (h0 o h).2.2 g
      · rw [hF _ h g hg, Act.L_one]) (n + 1) le_rfl
  set F := recu step (n + 1) with hFdef
  have key : ∀ m ≤ n + 1, ∀ o, X.deg (X.A.out o) < m → P F (X.A.out o) (F (bs (X.A.out o))) := by
    intro m
    induction m with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm o ho
      rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | ho
      · exact ih (by omega) o ho
      obtain ⟨f, hf, hagree⟩ := s o (by omega)
      have low : Low X.deg m (X.d (bs (X.A.out o))) :=
        hX.cx.sh.filt.low (low_bs (k := m + 1) (by omega)) fun _ _ => by omega
      have hfd : f (X.d (bs (X.A.out o))) = F (X.d (bs (X.A.out o))) := hagree _ (ho ▸ low)
      have ih' := ih (by omega)
      -- properties on chains below m
      have c1 : ∀ c, Low X.deg m c → Y.d (F c) = F (X.d c) := fun c hc =>
        eqv_congr (f := Y.d ∘ₗ F) (g := F ∘ₗ X.d) (hY.eqv.comp e) (e.comp hX.eqv)
          (fun o h => (ih' o h).2.1) (fun g b h => by rwa [hX.inv] at h) hc
      have c2 : ∀ c, Low X.deg m c → q (F c) = φ c := fun c hc =>
        eqv_congr (f := q ∘ₗ F) (hq.map.eqv.comp e) hφ.eqv
          (fun o h => (ih' o h).2.2) (fun g b h => by rwa [hX.inv] at h) hc
      rw [hf]; simp only [step]
      split_ifs with hz
      · obtain ⟨a1, a2, -⟩ := h0 o hz
        refine ⟨a1.cast hz.2.symm, ?_, a2⟩
        rw [hY.cx.hm0 a1, hX.cx.hm0 ((hm_bs X.deg _).cast hz.2), map_zero]
      · have hP : P f (X.A.out o) = P F (X.A.out o) := by funext y; simp only [P, hfd]
        rw [hP]
        refine pick_spec ?_
        rcases m with _ | r
        · have hb := (hm_bs X.deg (X.A.out o)).cast ho
          have := hq.fill hY (r := 0) (by omega) (w := F (X.d (bs (X.A.out o))))
            ⟨fun _ => by rw [hX.cx.hm0 hb, map_zero], fun s hs => by omega⟩
            (by rw [hX.cx.hm0 hb, map_zero, map_zero])
            (hφ.sh.hm hb) (by rw [c2 _ low, hφ.comm _ (low_bs (by omega))])
            fun e => hm' _ (by omega) (by omega)
          simpa only [P, ho] using this
        have hdm := hX.cx.hm ((hm_bs X.deg _).cast ho)
        have hFm : Y.Hm r (F (X.d (bs (X.A.out o)))) := hdm.map F fun b hb => by
          obtain ⟨o', t, rfl⟩ := exists_sm_out b
          rw [hX.inv] at hb
          rw [e.bs]
          exact hY.hm_L t ((ih' o' (by omega)).1.cast hb)
        have := hq.fill hY (r := r + 1) (by omega) (w := F (X.d (bs (X.A.out o))))
          ⟨by omega, fun s hs => hFm.cast (by omega)⟩ (by rw [c1 _ low, hX.cx.sq, map_zero])
          (hφ.sh.hm ((hm_bs X.deg _).cast ho)) (by rw [c2 _ low, hφ.comm _ (low_bs (by omega))])
          fun e => hm' _ (by omega) (by omega)
        simpa only [P, ho] using this
  have K := key (n + 1) le_rfl
  have hp : ∀ g b, X.deg (X.A.sm g b) < n + 1 → X.deg b < n + 1 := fun g b h => by
    rwa [hX.inv] at h
  refine ⟨F ∘ₗ pr (fun b => X.deg b < n + 1), ?_⟩
  have epr : Eqv X.A X.A (pr fun b => X.deg b < n + 1) := eqv_of fun g b => by
    simp only [pr_bs, hX.inv]; split_ifs <;> simp
  have hpr : ∀ c, Low X.deg (n + 1) c → (F ∘ₗ pr fun b => X.deg b < n + 1) c = F c :=
    fun c hc => by rw [LinearMap.comp_apply, Supp.pr_eq hc]
  refine ⟨⟨e.comp epr, fun b => ?_, fun c hc => ?_⟩, fun c hc => ?_, fun o ho => ?_⟩
  · rw [LinearMap.comp_apply, pr_bs]; split_ifs with hb
    · obtain ⟨o, t, rfl⟩ := exists_sm_out b
      rw [e.bs, hX.inv]
      exact Supp.mono (hY.hm_L t (K o (hp t _ hb)).1) fun _ h => by omega
    · rw [map_zero]; exact Supp.zero
  · rw [hpr c hc, hpr _ (hX.cx.low hc)]
    exact eqv_congr (f := Y.d ∘ₗ F) (g := F ∘ₗ X.d) (hY.eqv.comp e) (e.comp hX.eqv)
      (fun o h => (K o h).2.1) hp hc
  · rw [hpr c hc]
    exact eqv_congr (f := q ∘ₗ F) (hq.map.eqv.comp e) hφ.eqv (fun o h => (K o h).2.2) hp hc
  · obtain ⟨f, hf, -⟩ := s o (by omega)
    rw [hpr _ (low_bs (by omega)), hf]; simp [step, ho]

theorem exists_lift (hX : X.Good) (hY : Y.Good) (hZ : Z.Good) (hF : X.Free) {n : ℕ}
    {q : Mp Y.B Z.B} (hq : Fib Y Z n q) {φ : Mp X.B Z.B} (hφ : X.Map Z n φ)
    (v0 : X.B → Ch Y.B)
    (h0 : ∀ o, X.deg (X.A.out o) = 0 → Y.Hm 0 (v0 (X.A.out o)) ∧
      q (v0 (X.A.out o)) = φ (bs (X.A.out o)) ∧
      ∀ g, Y.A.L g (v0 (X.A.out o)) = v0 (X.A.out o)) :
    ∃ f, X.Map Y n f ∧ (∀ c, Low X.deg (n + 1) c → q (f c) = φ c) ∧
      ∀ o, X.deg (X.A.out o) = 0 → f (bs (X.A.out o)) = v0 (X.A.out o) := by
  obtain ⟨f, a, b, c⟩ := exists_liftG True hX hY hZ (fun b h => hF b fun e => h ⟨trivial, e⟩)
    (m' := n + 1) ⟨hq.map, fun r hr _ => hq.surj r hr, hq.ker⟩ hφ (fun b hb _ => by omega) v0 fun o h => h0 o h.2
  exact ⟨f, a, b, fun o h => c o ⟨trivial, h⟩⟩

/-- **Homotopy lemma.** An equivariant chain map vanishing in degree `0` into an exact
complex is null-homotopic. -/
theorem exists_htpy (hX : X.Good) (hY : Y.Good) (hF : X.Free) {n : ℕ} (hex : Y.Ex n)
    {δ : Mp X.B Y.B} (hδ : X.Map Y (n - 1) δ) (h0 : ∀ c, X.Hm 0 c → δ c = 0) :
    ∃ h : Mp X.B Y.B, Eqv X.A Y.A h ∧ Sh X.deg Y.deg 1 0 h ∧ (∀ c, X.Hm 0 c → h c = 0) ∧
      ∀ c, Low X.deg n c → Y.d (h c) + h (X.d c) = δ c := by
  let P : Mp X.B Y.B → X.B → Ch Y.B → Prop := fun f b y =>
    Y.Hm (X.deg b + 1) y ∧ Y.d y = δ (bs b) - f (X.d (bs b))
  let step : Mp X.B Y.B → X.B → Ch Y.B := fun f b => if X.deg b = 0 then 0 else pick (P f b)
  obtain ⟨e, -, s⟩ := recu_spec hX step n (fun f o ho g hg => by
      simp only [step]; split_ifs with h
      · simp
      · rw [hF _ h g hg, Act.L_one]) n le_rfl
  set F := recu step n with hFdef
  have hp : ∀ m g b, X.deg (X.A.sm g b) < m → X.deg b < m := fun m g b h => by
    rwa [hX.inv] at h
  have key : ∀ m ≤ n, ∀ o, X.deg (X.A.out o) < m → P F (X.A.out o) (F (bs (X.A.out o))) := by
    intro m
    induction m with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm o ho
      rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | ho
      · exact ih (by omega) o ho
      obtain ⟨f, hf, hagree⟩ := s o (by omega)
      have low : Low X.deg m (X.d (bs (X.A.out o))) :=
        hX.cx.sh.filt.low (low_bs (k := m + 1) (by omega)) fun _ _ => by omega
      have hfd : f (X.d (bs (X.A.out o))) = F (X.d (bs (X.A.out o))) := hagree _ (ho ▸ low)
      have ih' := ih (by omega)
      have c1 : ∀ c, Low X.deg m c → Y.d (F c) = δ c - F (X.d c) := fun c hc =>
        eqv_congr (f := Y.d ∘ₗ F) (g := δ - F ∘ₗ X.d) (hY.eqv.comp e) (hδ.eqv.sub (e.comp hX.eqv))
          (fun o h => (ih' o h).2) (hp m) hc
      rw [hf]; simp only [step]
      split_ifs with hz
      · have hb := (hm_bs X.deg (X.A.out o)).cast hz
        exact ⟨Supp.zero, by rw [h0 _ hb, hX.cx.hm0 hb]; simp⟩
      · obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        subst hr
        have hP : P f (X.A.out o) = P F (X.A.out o) := by funext y; simp only [P, hfd]
        rw [hP]
        refine pick_spec ?_
        have hb := (hm_bs X.deg (X.A.out o)).cast ho
        have hdm := hX.cx.hm hb
        have hFm : Y.Hm (r + 1) (F (X.d (bs (X.A.out o)))) := hdm.map F fun b hb => by
          obtain ⟨o', t, rfl⟩ := exists_sm_out b
          rw [hX.inv] at hb
          rw [e.bs]
          exact hY.hm_L t ((ih' o' (by omega)).1.cast (by omega))
        have := hex (r + 1) (by omega) (δ (bs (X.A.out o)) - F (X.d (bs (X.A.out o))))
          ((hδ.sh.hm hb).sub hFm) (by
            rw [map_sub, c1 _ low, hδ.comm_hm hb (by omega), hX.cx.sq, map_zero]; simp)
        simpa only [P, ho] using this
  have K := key n le_rfl
  have epr : Eqv X.A X.A (pr fun b => X.deg b < n) := eqv_of fun g b => by
    simp only [pr_bs, hX.inv]; split_ifs <;> simp
  have hpr : ∀ c, Low X.deg n c → (F ∘ₗ pr fun b => X.deg b < n) c = F c :=
    fun c hc => by rw [LinearMap.comp_apply, Supp.pr_eq hc]
  refine ⟨F ∘ₗ pr (fun b => X.deg b < n), e.comp epr, fun b => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [LinearMap.comp_apply, pr_bs]; split_ifs with hb
    · obtain ⟨o, t, rfl⟩ := exists_sm_out b
      rw [e.bs, hX.inv]
      exact Supp.mono (hY.hm_L t (K o (hp n t _ hb)).1) fun _ h => by omega
    · rw [map_zero]; exact Supp.zero
  · refine eqv_congr (g := 0) (e.comp epr) eqv_zero (fun o ho => ?_)
      (fun g b h => by rwa [hX.inv] at h) hc
    rw [LinearMap.comp_apply, pr_bs]; split_ifs with hb
    · obtain ⟨f, hf, -⟩ := s o hb
      rw [hf]; simp [step, ho]
    · rw [map_zero]; rfl
  · rw [hpr c hc, hpr _ (hX.cx.low hc)]
    have := eqv_congr (f := Y.d ∘ₗ F) (g := δ - F ∘ₗ X.d) (hY.eqv.comp e)
      (hδ.eqv.sub (e.comp hX.eqv)) (fun o h => (K o h).2) (hp n) hc
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at this
    rw [this]; abel

end Cx
