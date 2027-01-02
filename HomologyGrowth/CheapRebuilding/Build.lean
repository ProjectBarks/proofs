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

public import HomologyGrowth.CheapRebuilding.Cx

@[expose] public section

/-!
# Auxiliary constructions on complexes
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

variable {B C D' : Type} {G : Type} [Group G]

/-- Pullback of chains along an injection. -/
def pull (e : B → C) : Mp C B := lin fun c => if h : ∃ b, e b = c then bs h.choose else 0

theorem pull_push {e : B → C} (he : Function.Injective e) (c : Ch B) : pull e (push e c) = c := by
  have : pull e ∘ₗ push e = LinearMap.id := mp_ext fun b => by
    have h : ∃ b', e b' = e b := ⟨b, rfl⟩
    simp only [LinearMap.comp_apply, push_single, pull, lin_single, one_smul, dite_eq_left h,
      LinearMap.id_apply, he h.choose_spec]
  exact LinearMap.congr_fun this c

theorem pull_bs {e : B → C} (he : Function.Injective e) (b : B) : pull e (bs (e b)) = bs b := by
  simpa using pull_push he (bs b)

theorem pull_out {e : B → C} {c : C} (h : ¬ ∃ b, e b = c) : pull e (bs c) = 0 := by
  simp [pull, h]

theorem push_pull (e : B → C) (c : Ch C) : push e (pull e c) = pr (fun c => ∃ b, e b = c) c := by
  have : push e ∘ₗ pull e = pr (fun c => ∃ b, e b = c) := mp_ext fun c => by
    rw [LinearMap.comp_apply, pr_bs]
    split_ifs with h
    · obtain ⟨b, rfl⟩ := h
      have h : ∃ b', e b' = e b := ⟨b, rfl⟩
      simp only [pull, lin_single, one_smul, dite_eq_left h, push_single, h.choose_spec]
    · rw [pull_out h, map_zero]
  exact LinearMap.congr_fun this c

theorem push_pull_eq {e : B → C} {c : Ch C} (h : Supp (fun c => ∃ b, e b = c) c) :
    push e (pull e c) = c := by rw [push_pull, h.pr_eq]

theorem push_inj {e : B → C} (he : Function.Injective e) : Function.Injective (push e) :=
  Function.LeftInverse.injective (pull_push he)

theorem supp_pull {e : B → C} (he : Function.Injective e) {p : C → Prop} {c : Ch C}
    (h : Supp p c) : Supp (fun b => p (e b)) (pull e c) := h.map _ fun c hc => by
  by_cases h' : ∃ b, e b = c
  · obtain ⟨b, rfl⟩ := h'; rw [pull_bs he]; exact Supp.single (p := fun b => p (e b)) hc 1
  · rw [pull_out h']; exact Supp.zero

theorem supp_range (e : B → C) (c : Ch B) : Supp (fun c => ∃ b, e b = c) (push e c) :=
  supp_push (p := fun _ => True) e (fun _ _ => trivial) fun b _ => ⟨b, rfl⟩

theorem push_id (c : Ch B) : push id c = c := by
  have : push (id : B → B) = LinearMap.id := mp_ext fun b => by simp
  rw [this]; rfl

theorem mp_apply_ext {f g : Mp B C} (h : ∀ b, f (bs b) = g (bs b)) (c : Ch B) : f c = g c := by
  rw [mp_ext h]

theorem sh_push {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} (e : B → C)
    (he : ∀ b, deg' (e b) + t = deg b + s) : Sh deg deg' s t (push e) := fun b => by
  rw [push_single]; exact Supp.single (p := fun c => deg' c + t = deg b + s) (he b) 1

theorem sh_zero {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} : Sh deg deg' s t (0 : Mp B C) :=
  fun _ => Supp.zero

theorem Sh.add {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f g : Mp B C} (hf : Sh deg deg' s t f)
    (hg : Sh deg deg' s t g) : Sh deg deg' s t (f + g) := fun b => (hf b).add (hg b)
theorem Sh.sub {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f g : Mp B C} (hf : Sh deg deg' s t f)
    (hg : Sh deg deg' s t g) : Sh deg deg' s t (f - g) := fun b => (hf b).sub (hg b)
theorem Sh.neg {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f) :
    Sh deg deg' s t (-f) := fun b => (hf b).neg
theorem Sh.congr {deg : B → ℕ} {deg' : C → ℕ} {s t s' t' : ℕ} {f : Mp B C}
    (hf : Sh deg deg' s t f) (e : s + t' = s' + t) : Sh deg deg' s' t' f :=
  fun b => (hf b).mono fun _ h => by omega
theorem Sh.comp {deg : B → ℕ} {deg' : C → ℕ} {deg'' : D' → ℕ} {s t s' t' : ℕ} {f : Mp B C}
    {g : Mp C D'} (hg : Sh deg' deg'' s' t' g) (hf : Sh deg deg' s t f) :
    Sh deg deg'' (s + s') (t + t') (g ∘ₗ f) := Cx.sh_comp hg hf

/-- Total augmentation. -/
def tot : Ch B →ₗ[ℤ] ℤ := lin fun _ => 1
@[simp] theorem tot_single (b : B) (a : ℤ) : tot (single b a) = a := by simp [tot]
@[simp] theorem tot_push (e : B → C) (c : Ch B) : tot (push e c) = tot c := by
  have : tot ∘ₗ push e = (tot : Ch B →ₗ[ℤ] ℤ) := mp_ext fun b => by simp
  exact LinearMap.congr_fun this c

namespace Act

def triv (G B : Type) [Group G] : Act G B := ⟨fun _ b => b, fun _ => rfl, fun _ _ _ => rfl⟩

def sum (A : Act G B) (A' : Act G C) : Act G (B ⊕ C) :=
  ⟨fun g => Sum.map (A.sm g) (A'.sm g), fun x => by cases x <;> simp [A.one, A'.one],
    fun g h x => by cases x <;> simp [A.mul, A'.mul]⟩

def sub (A : Act G B) (p : B → Prop) (hp : ∀ g b, p b → p (A.sm g b)) : Act G {b // p b} :=
  ⟨fun g b => ⟨A.sm g b, hp g b b.2⟩, fun b => Subtype.ext (A.one _),
    fun g h b => Subtype.ext (A.mul _ _ _)⟩

def opt (A : Act G B) : Act G (Option B) :=
  ⟨fun g => Option.map (A.sm g), fun x => by cases x <;> simp [A.one],
    fun g h x => by cases x <;> simp [A.mul]⟩

/-- Disjoint union of coset spaces. -/
def cosets {J : Type} (st : J → Subgroup G) : Act G (Σ j, G ⧸ st j) :=
  ⟨fun g x => ⟨x.1, g • x.2⟩, fun x => by simp, fun g h x => by simp [mul_smul]⟩

def sigma {J : Type} {E : J → Type} (A : ∀ j, Act G (E j)) : Act G (Σ j, E j) :=
  ⟨fun g x => ⟨x.1, (A x.1).sm g x.2⟩, fun x => by simp [(A _).one],
    fun g h x => by simp [(A _).mul]⟩

theorem finite_orb (A : Act G B) {J : Type} [Finite J] (e : J → B)
    (h : ∀ b, ∃ j g, A.sm g (e j) = b) : Finite A.Orb :=
  Finite.of_surjective (fun j => A.orb (e j)) fun o => by
    obtain ⟨j, g, hg⟩ := h (A.out o)
    exact ⟨j, by simp only; rw [← A.orb_sm g, hg, orb_out]⟩

end Act

namespace Cx

/-! ### The zero complex and augmentations -/

abbrev zero (G : Type) [Group G] : Cx G := ⟨Empty, Act.triv G _, fun e => e.elim, 0⟩

theorem zero_good : (zero G).Good :=
  ⟨⟨fun e => e.elim, fun c => rfl⟩, fun _ e => e.elim, fun _ _ => Subsingleton.elim _ _⟩

theorem mapZero (X : Cx G) (n : ℕ) : X.Map (zero G) n 0 := ⟨eqv_zero, sh_zero, fun _ _ => Subsingleton.elim _ _⟩

theorem fib_zero {Y : Cx G} {n : ℕ} (h : Y.Ex n) : Fib Y (zero G) n 0 :=
  ⟨mapZero Y n, fun _ _ x _ => ⟨0, Supp.zero, Subsingleton.elim (α := Ch Empty) _ _⟩,
    fun r hr z hz hd _ => by
      obtain ⟨c, hc, e⟩ := h r hr z hz hd; exact ⟨c, hc, e, rfl⟩⟩

/-- `b` is the unique cell of degree `0` of `X`. -/
def AugAt (X : Cx G) (b : X.B) : Prop := X.deg b = 0 ∧ ∀ b', X.deg b' = 0 → b' = b

/-- `X` has exactly one cell of degree `0`. -/
def Aug (X : Cx G) : Prop := ∃ b, X.AugAt b

variable {X Y Z : Cx G}

theorem AugAt.sm0 {b : X.B} (h : X.AugAt b) (hX : X.Good) (g : G) : X.A.sm g b = b :=
  h.2 _ ((hX.inv g _).trans h.1)

theorem AugAt.hm0 {b : X.B} (h : X.AugAt b) {c : Ch X.B} (hc : X.Hm 0 c) : c = tot c • bs b := by
  have : c = c b • bs b := by
    ext b'; by_cases e : b' = b
    · subst e; simp
    · have : c b' = 0 := by by_contra hne; exact e (h.2 b' (hc b' hne))
      simp [this, e]
  conv_rhs => rw [this]
  simpa using this

theorem AugAt.hm {b : X.B} (h : X.AugAt b) : X.Hm 0 (bs b) := (hm_bs X.deg _).cast h.1

theorem Aug.fix0 (h : X.Aug) (hX : X.Good) {c : Ch X.B} (hc : X.Hm 0 c) (g : G) :
    X.A.L g c = c := by
  obtain ⟨b, h⟩ := h
  rw [h.hm0 hc, map_smul, Act.L_single, h.sm0 hX]

theorem Aug.ext0 (h : X.Aug) {c c' : Ch X.B} (hc : X.Hm 0 c) (hc' : X.Hm 0 c')
    (e : tot c = tot c') : c = c' := by
  obtain ⟨b, h⟩ := h
  rw [h.hm0 hc, h.hm0 hc', e]

theorem Aug.exists0 (h : X.Aug) (a : ℤ) : ∃ c, X.Hm 0 c ∧ tot c = a := by
  obtain ⟨b, h⟩ := h
  exact ⟨a • bs b, h.hm.smul a, by simp⟩

/-- `f` preserves augmentations. -/
def Over (X Y : Cx G) (f : Mp X.B Y.B) : Prop := ∀ c, X.Hm 0 c → tot (f c) = tot c

theorem Over.eq (hY : Y.Aug) {n m : ℕ} {f g : Mp X.B Y.B} (hf : X.Map Y n f) (hg : X.Map Y m g)
    (of : Over X Y f) (og : Over X Y g) {c : Ch X.B} (hc : X.Hm 0 c) : f c = g c :=
  hY.ext0 (hf.sh.hm hc) (hg.sh.hm hc) ((of c hc).trans (og c hc).symm)

theorem Over.comp {n : ℕ} {f : Mp X.B Y.B} {g : Mp Y.B Z.B} (hg : Over Y Z g) (hf : Over X Y f)
    (mf : X.Map Y n f) : Over X Z (g ∘ₗ f) := fun c hc => by
  rw [LinearMap.comp_apply, hg _ (mf.sh.hm hc), hf c hc]

theorem over_id : Over X X LinearMap.id := fun _ _ => rfl
theorem over_push (e : X.B → Y.B) : Over X Y (push e) := fun _ _ => tot_push _ _

theorem over_of {b : X.B} (h : X.AugAt b) {f : Mp X.B Y.B} (hf : tot (f (bs b)) = 1) :
    Over X Y f := fun c hc => by rw [h.hm0 hc, map_smul, map_smul, hf]; simp

theorem out0 {b : X.B} (h : X.AugAt b) (hX : X.Good) : X.A.out (X.A.orb b) = b :=
  h.2 _ ((hX.deg_out _).trans h.1)

/-- **Comparison theorem.** -/
theorem exists_cmp (hX : X.Good) (hY : Y.Good) (hF : X.Free) (aX : X.Aug) (aY : Y.Aug) {n : ℕ}
    (hex : Y.Ex n) : ∃ f, X.Map Y n f ∧ Over X Y f := by
  obtain ⟨b, hb⟩ := aX
  obtain ⟨v, hv, tv⟩ := aY.exists0 1
  obtain ⟨f, hf, -, h0⟩ := exists_lift hX hY zero_good hF (fib_zero hex) (mapZero X n)
    (fun _ => v) fun _ _ => ⟨hv, Subsingleton.elim (α := Ch Empty) _ _, aY.fix0 hY hv⟩
  refine ⟨f, hf, over_of hb ?_⟩
  have := h0 (X.A.orb b) (by rw [out0 hb hX]; exact hb.1)
  rw [out0 hb hX] at this
  rw [this, tv]

/-- Strict lifting over the augmentation. -/
theorem exists_lift' (hX : X.Good) (hY : Y.Good) (hZ : Z.Good) (hF : X.Free) (aX : X.Aug)
    (aY : Y.Aug) (aZ : Z.Aug) {n : ℕ} {q : Mp Y.B Z.B} (hq : Fib Y Z n q) (oq : Over Y Z q)
    {φ : Mp X.B Z.B} (hφ : X.Map Z n φ) (oφ : Over X Z φ) :
    ∃ f, X.Map Y n f ∧ Over X Y f ∧ ∀ c, Low X.deg (n + 1) c → q (f c) = φ c := by
  obtain ⟨b, hb⟩ := aX
  obtain ⟨v, hv, tv⟩ := aY.exists0 1
  obtain ⟨f, hf, h1, h0⟩ := exists_lift hX hY hZ hF hq hφ
    (fun _ => v) fun o ho => ⟨hv, by
      rw [hb.2 _ ho]
      exact aZ.ext0 (hq.map.sh.hm hv) (hφ.sh.hm hb.hm) (by rw [oq _ hv, oφ _ hb.hm, tv]; simp),
      aY.fix0 hY hv⟩
  refine ⟨f, hf, over_of hb ?_, h1⟩
  have := h0 (X.A.orb b) (by rw [out0 hb hX]; exact hb.1)
  rw [out0 hb hX] at this
  rw [this, tv]

/-- Two comparison maps are homotopic. -/
theorem exists_htpy' (hX : X.Good) (hY : Y.Good) (hF : X.Free) (aY : Y.Aug) {n : ℕ}
    (hex : Y.Ex n) {f g : Mp X.B Y.B} (hf : X.Map Y (n - 1) f) (hg : X.Map Y (n - 1) g)
    (of : Over X Y f) (og : Over X Y g) :
    ∃ h : Mp X.B Y.B, Eqv X.A Y.A h ∧ Sh X.deg Y.deg 1 0 h ∧ (∀ c, X.Hm 0 c → h c = 0) ∧
      ∀ c, Low X.deg n c → Y.d (h c) + h (X.d c) = f c - g c :=
  exists_htpy hX hY hF hex (δ := f - g)
    ⟨hf.eqv.sub hg.eqv, hf.sh.sub hg.sh, fun c hc => by
      simp only [LinearMap.sub_apply, map_sub, hf.comm c hc, hg.comm c hc]⟩
    fun c hc => by simp [of.eq aY hf hg og hc]

/-! ### Subcomplexes -/

/-- The subcomplex on an invariant set of cells. -/
abbrev sub (X : Cx G) (p : X.B → Prop) (hp : ∀ g b, p b → p (X.A.sm g b)) : Cx G :=
  ⟨{b // p b}, X.A.sub p hp, fun b => X.deg b, pull Subtype.val ∘ₗ X.d ∘ₗ push Subtype.val⟩

section sub
variable {p : X.B → Prop} {hp : ∀ g b, p b → p (X.A.sm g b)}

theorem supp_val {c : Ch X.B} (h : Supp p c) : Supp (fun c => ∃ b : {b // p b}, b.1 = c) c :=
  h.mono fun b hb => ⟨⟨b, hb⟩, rfl⟩

variable (hcl : ∀ b, p b → Supp p (X.d (bs b)))
include hcl

theorem sub_d (c : Ch {b // p b}) :
    push Subtype.val ((X.sub p hp).d c) = X.d (push Subtype.val c) :=
  push_pull_eq (supp_val ((supp_range _ c).map X.d fun _ ⟨b, e⟩ => e ▸ hcl b.1 b.2))

theorem sub_good (hX : X.Good) : (X.sub p hp).Good where
  cx := ⟨fun b => by
      change Supp _ (pull Subtype.val (X.d (push Subtype.val (single b 1))))
      rw [push_single]; exact supp_pull Subtype.val_injective (hX.cx.sh b.1),
    fun c => push_inj Subtype.val_injective (by rw [sub_d hcl, sub_d hcl, hX.cx.sq, map_zero])⟩
  inv g b := hX.inv g b.1
  eqv g c := push_inj Subtype.val_injective (by
    have e : ∀ c : Ch {b // p b}, push Subtype.val ((X.sub p hp).A.L g c) =
        X.A.L g (push Subtype.val c) := eqv_push (A := (X.sub p hp).A) (A' := X.A) _ (fun _ _ => rfl) g
    rw [sub_d hcl, e, e, sub_d hcl, hX.eqv])

theorem sub_map (n : ℕ) : (X.sub p hp).Map X n (push Subtype.val) :=
  ⟨eqv_push _ fun _ _ => rfl, sh_push _ fun _ => rfl, fun c _ => (sub_d hcl c).symm⟩

theorem sub_exAt {r : ℕ} (h : ∀ z, X.Hm r z → Supp p z → X.d z = 0 →
    ∃ c, X.Hm (r + 1) c ∧ Supp p c ∧ X.d c = z) : (X.sub p hp).ExAt r := by
  intro (z : Ch {b // p b}) hz hd
  obtain ⟨c, hc, hpc, e⟩ := h (push Subtype.val z) (supp_push _ hz fun _ h => h)
    ((supp_range _ z).mono fun _ ⟨b, e⟩ => e ▸ b.2) (by rw [← sub_d (hp := hp) hcl, hd, map_zero])
  refine ⟨pull Subtype.val c, supp_pull Subtype.val_injective hc,
    push_inj Subtype.val_injective ?_⟩
  rw [sub_d hcl, push_pull_eq (supp_val hpc), e]

end sub

theorem sub_aug {p : X.B → Prop} {hp : ∀ g b, p b → p (X.A.sm g b)} (aX : X.Aug)
    (h0 : ∀ b, X.deg b = 0 → p b) : (X.sub p hp).Aug := by
  obtain ⟨b, hb⟩ := aX
  exact ⟨⟨b, h0 b hb.1⟩, hb.1, fun b' h => Subtype.ext (hb.2 _ h)⟩

/-! ### Attaching cells -/

/-- The attaching map. -/
def attMap (X : Cx G) {J : Type} (st : J → Subgroup G) (att : J → Ch X.B) :
    Mp (Σ j, G ⧸ st j) X.B :=
  lin fun x => X.A.L x.2.out (att x.1)

/-- Attach, for each `j`, an orbit of cells of degree `r + 1` with stabilizer `st j` along the
cycle `att j`. -/
abbrev attach (X : Cx G) (r : ℕ) {J : Type} (st : J → Subgroup G) (att : J → Ch X.B) : Cx G :=
  ⟨X.B ⊕ (Σ j, G ⧸ st j), X.A.sum (Act.cosets st), Sum.elim X.deg fun _ => r + 1,
    push Sum.inl ∘ₗ (X.d ∘ₗ (splSum _ _).fst + attMap X st att ∘ₗ (splSum _ _).snd)⟩

section attach
variable {r : ℕ} {J : Type} {st : J → Subgroup G} {att : J → Ch X.B}


theorem attach_d (c : Ch (X.attach r st att).B) :
    (X.attach r st att).d c = push Sum.inl (X.d ((splSum _ _).fst c) +
      attMap X st att ((splSum _ _).snd c)) := rfl

theorem splSum_l (b : B) : (splSum B C).l b = Sum.inl b := rfl
theorem splSum_r (b : C) : (splSum B C).r b = Sum.inr b := rfl

theorem fst_inl' (c : Ch B) : (splSum B C).fst (push Sum.inl c) = c := (splSum B C).fst_inl c
theorem snd_inl' (c : Ch B) : (splSum B C).snd (push Sum.inl c) = 0 := (splSum B C).snd_inl c
theorem fst_inr' (c : Ch C) : (splSum B C).fst (push Sum.inr c) = 0 := (splSum B C).fst_inr c
theorem snd_inr' (c : Ch C) : (splSum B C).snd (push Sum.inr c) = c := (splSum B C).snd_inr c
theorem sum_total (c : Ch (B ⊕ C)) :
    push Sum.inl ((splSum B C).fst c) + push Sum.inr ((splSum B C).snd c) = c :=
  (splSum B C).total c

theorem attMap_mk (hfix : ∀ j, ∀ g ∈ st j, X.A.L g (att j) = att j) (j : J) (g : G) :
    attMap X st att (bs ⟨j, (g : G ⧸ st j)⟩) = X.A.L g (att j) := by
  simp only [attMap, lin_single, one_smul]
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (st j) g
  rw [e, Act.L_mul, hfix j h h.2]

theorem coset_ind {P : (Σ j, G ⧸ st j) → Prop} (h : ∀ j (g : G), P ⟨j, g⟩) (x : Σ j, G ⧸ st j) :
    P x := by
  obtain ⟨j, q⟩ := x
  induction q using QuotientGroup.induction_on with | H g => exact h j g

variable (hX : X.Good) (hatt : ∀ j, X.Hm r (att j) ∧ X.d (att j) = 0)
  (hfix : ∀ j, ∀ g ∈ st j, X.A.L g (att j) = att j)

theorem sum_L_inl (A : Act G B) (A' : Act G C) (g : G) (c : Ch B) :
    (A.sum A').L g (push Sum.inl c) = push Sum.inl (A.L g c) := by
  unfold Act.L; rw [push_push, push_push]; rfl
theorem sum_L_inr (A : Act G B) (A' : Act G C) (g : G) (c : Ch C) :
    (A.sum A').L g (push Sum.inr c) = push Sum.inr (A'.L g c) := by
  unfold Act.L; rw [push_push, push_push]; rfl
theorem sum_fst_L (A : Act G B) (A' : Act G C) (g : G) (c : Ch (B ⊕ C)) :
    (splSum B C).fst ((A.sum A').L g c) = A.L g ((splSum B C).fst c) := by
  conv_lhs => rw [← sum_total c]
  rw [map_add, sum_L_inl, sum_L_inr, map_add, fst_inl', fst_inr', add_zero]
theorem sum_snd_L (A : Act G B) (A' : Act G C) (g : G) (c : Ch (B ⊕ C)) :
    (splSum B C).snd ((A.sum A').L g c) = A'.L g ((splSum B C).snd c) := by
  conv_lhs => rw [← sum_total c]
  rw [map_add, sum_L_inl, sum_L_inr, map_add, snd_inl', snd_inr', zero_add]

theorem attach_d_inl (c : Ch X.B) :
    (X.attach r st att).d (push Sum.inl c) = push Sum.inl (X.d c) := by
  rw [attach_d, fst_inl', snd_inl', map_zero, add_zero]
theorem attach_d_inr (c : Ch (Σ j, G ⧸ st j)) :
    (X.attach r st att).d (push Sum.inr c) = push Sum.inl (attMap X st att c) := by
  rw [attach_d, fst_inr', snd_inr', map_zero, zero_add]

include hX hatt in
theorem attMap_hm (c : Ch (Σ j, G ⧸ st j)) : X.Hm r (attMap X st att c) :=
  Supp.map (p := fun _ => True) (fun _ _ => trivial) _ fun x _ => by
    simp only [attMap, lin_single, one_smul]; exact hX.hm_L _ (hatt x.1).1

include hX hatt in
theorem attMap_d (c : Ch (Σ j, G ⧸ st j)) : X.d (attMap X st att c) = 0 :=
  mp_apply_ext (f := X.d ∘ₗ attMap X st att) (g := 0) (fun x => by
    simp [attMap, hX.eqv _ _, (hatt x.1).2]) c

include hX hatt hfix in
theorem attach_good : (X.attach r st att).Good where
  cx := isCx_of (fun x => by
      rcases x with b | x
      · rw [show (X.attach r st att).d (bs (Sum.inl b)) = _ from
          (congrArg _ (push_single Sum.inl b 1).symm).trans (attach_d_inl _)]
        exact ⟨fun e => by rw [hX.cx.hm0 ((hm_bs X.deg b).cast e), map_zero],
          fun s e => supp_push _ (hX.cx.hm ((hm_bs X.deg b).cast e)) fun _ h => h⟩
      · rw [show (X.attach r st att).d (bs (Sum.inr x)) = _ from
          (congrArg _ (push_single Sum.inr x 1).symm).trans (attach_d_inr _)]
        exact ⟨fun e => absurd e (Nat.succ_ne_zero _), fun s e =>
          Hm.cast (supp_push (q := fun b => (X.attach r st att).deg b = r) Sum.inl (attMap_hm hX hatt _)
            fun _ h => h) (Nat.succ.inj e)⟩)
    (fun x => by
      rw [attach_d (bs x), attach_d_inl, map_add, hX.cx.sq, attMap_d hX hatt]; simp)
  inv g x := by rcases x with b | x; exacts [hX.inv g b, rfl]
  eqv g c := by
    change _ = (X.A.sum (Act.cosets st)).L g _
    rw [attach_d, attach_d, sum_fst_L, sum_snd_L, sum_L_inl, map_add (X.A.L g), hX.eqv]
    congr 2
    refine eqv_of (A := Act.cosets st) (A' := X.A) (f := attMap X st att) (fun g x => ?_) g _
    induction x using coset_ind with | h j k => ?_
    change attMap X st att (bs ⟨j, ((g * k : G) : G ⧸ st j)⟩) = _
    rw [attMap_mk hfix, attMap_mk hfix, Act.L_mul]

theorem attach_map (n : ℕ) : X.Map (X.attach r st att) n (push Sum.inl) :=
  ⟨fun g c => (sum_L_inl _ _ g c).symm, sh_push _ fun _ => rfl, fun c _ => attach_d_inl c⟩

theorem attach_aug (aX : X.Aug) : (X.attach r st att).Aug := by
  obtain ⟨b, hb⟩ := aX
  refine ⟨Sum.inl b, hb.1, fun x hx => ?_⟩
  rcases x with b' | x
  · rw [hb.2 b' hx]
  · exact absurd hx (Nat.succ_ne_zero _)

theorem attach_free (hF : X.Free) (hst : ∀ j, st j = ⊥) : (X.attach r st att).Free := by
  rintro (b | ⟨j, q⟩) hx g hg
  · exact hF b hx g (Sum.inl.inj hg)
  · have hg' : g • q = q := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hg)).2
    induction q using QuotientGroup.induction_on with | H k => ?_
    change ((g * k : G) : G ⧸ st j) = k at hg'
    rw [QuotientGroup.eq] at hg'
    have : (g * k)⁻¹ * k ∈ (⊥ : Subgroup G) := hst j ▸ hg'
    rw [Subgroup.mem_bot, inv_mul_eq_one] at this
    simpa using this

theorem attach_fin [Finite J] (h : X.Fin') : (X.attach r st att).Fin' := by
  have : Finite X.A.Orb := h
  refine Act.finite_orb _ (J := X.A.Orb ⊕ J)
    (Sum.elim (fun o => Sum.inl (X.A.out o)) fun j => Sum.inr ⟨j, ((1 : G) : G ⧸ st j)⟩) ?_
  rintro (b | x)
  · exact ⟨Sum.inl (X.A.orb b), X.A.tr b, congrArg Sum.inl (X.A.sm_tr b)⟩
  · induction x using coset_ind with | h j k => ?_
    exact ⟨Sum.inr j, k, by
      change Sum.inr (⟨j, ((k * 1 : G) : G ⧸ st j)⟩ : Σ j, G ⧸ st j) = _; rw [mul_one]⟩

theorem attach_exists_inl {s : ℕ} (hs : s ≠ r + 1) {z : Ch (X.attach r st att).B}
    (hz : (X.attach r st att).Hm s z) : ∃ c, X.Hm s c ∧ push Sum.inl c = z := by
  obtain ⟨h1, h2⟩ := (splSum _ _).supp_iff.1 hz
  refine ⟨_, h1, ?_⟩
  have : (splSum _ _).snd z = 0 := h2.eq_zero fun _ h => hs h.symm
  conv_rhs => rw [← sum_total z, this, map_zero, add_zero]

theorem attach_exAt_of_ne {s : ℕ} (hs : s ≠ r + 1) (h : X.ExAt s) :
    (X.attach r st att).ExAt s := fun z hz hd => by
  obtain ⟨w, hw, rfl⟩ := attach_exists_inl hs hz
  rw [attach_d_inl] at hd
  obtain ⟨c, hc, rfl⟩ := h w hw (push_inj Sum.inl_injective (hd.trans (map_zero _).symm))
  exact ⟨_, supp_push (q := fun b => (X.attach r st att).deg b = s + 1) Sum.inl hc fun _ h => h, attach_d_inl c⟩

include hfix in
/-- Attached cells kill every cycle in the span of the translates of the attaching cycles. -/
theorem attach_exAt (hgen : ∀ z, X.Hm r z → X.d z = 0 →
    z ∈ Submodule.span ℤ {w | ∃ j g, w = X.A.L g (att j)}) : (X.attach r st att).ExAt r := by
  intro z hz hd
  obtain ⟨w, hw, rfl⟩ := attach_exists_inl (Nat.ne_of_lt (Nat.lt_succ_self r)) hz
  rw [attach_d_inl] at hd
  have hle : Submodule.span ℤ {w | ∃ j g, w = X.A.L g (att j)} ≤
      LinearMap.range (attMap X st att) := Submodule.span_le.2 (by
    rintro _ ⟨j, g, rfl⟩; exact ⟨_, attMap_mk hfix j g⟩)
  obtain ⟨c, rfl⟩ := hle (hgen w hw (push_inj Sum.inl_injective (hd.trans (map_zero _).symm)))
  exact ⟨_, supp_push (p := fun _ => True) _ (fun _ _ => trivial) fun _ _ => rfl, attach_d_inr c⟩

end attach

/-- The complex consisting of the augmentation cell alone. -/
abbrev pt (G : Type) [Group G] : Cx G := ⟨Unit, Act.triv G _, fun _ => 0, 0⟩

theorem pt_good : (pt G).Good :=
  ⟨⟨fun _ => Supp.zero, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => by simp⟩

theorem pt_aug : (pt G).Aug := ⟨(), rfl, fun _ _ => rfl⟩

end Cx

end
end CheapRebuilding
