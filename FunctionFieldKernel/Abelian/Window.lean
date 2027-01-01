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

public import FunctionFieldKernel.Abelian.Growth
public import FunctionFieldKernel.Abelian.Rank

/-!
# The abelian window at one place (Lemma 20)

`Loc H` records what is used about a local group `H = SL₂(k_v)`. The group embeds in an
ambient group `G` through `ι`, and `Kc = ι(C 0) R` is a compact open subgroup of `G`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Module Submodule Finset

/-- The data used about a local group `H`. `C 0` is the maximal compact subgroup, `C m`
its congruence subgroups, `b` a translation and `ball n` the union of `C 0 * b^i * C 0`
for `i ≤ n`. -/
structure Loc (H : Type*) [Group H] where
  C : ℕ → Subgroup H
  anti : Antitone C
  conj : ∀ m, ∀ k ∈ C 0, ∀ g ∈ C m, k⁻¹ * g * k ∈ C m
  b : H
  ball : ℕ → Set H
  ball_mono : Monotone ball
  ball_mul : ∀ n, ∀ k ∈ C 0, ∀ g ∈ ball n, k * g ∈ ball n
  one_mem : (1 : H) ∈ ball 0
  step : ∀ n, ∀ g ∈ ball n, b * g ∈ ball (n + 1)
  exhaust : ∀ g, ∃ n, g ∈ ball n
  decomp : ∀ n, ∀ g ∈ ball n, ∃ i ≤ n, ∃ k₁ ∈ C 0, ∃ k₂ ∈ C 0, g = k₁ * b ^ i * k₂
  mk_ball : ∀ n i, i ≤ n → ∀ k₁ ∈ C 0, ∀ k₂ ∈ C 0, k₁ * b ^ i * k₂ ∈ ball n
  inter : ∀ m n, 1 ≤ m → ∀ g ∈ ball n, ∀ h ∈ C (m + 2 * n), g⁻¹ * h * g ∈ C m
  cover : ∀ m, ∃ T : Finset H, (∀ t ∈ T, t ∈ C 0) ∧ ∀ k ∈ C 0, ∃ t ∈ T, t⁻¹ * k ∈ C m
  top_of_pow : ∀ (N : Subgroup H) (m i : ℕ), C m ≤ N → 1 ≤ i → b ^ i ∈ N → N = ⊤
  tor : ∀ m, ∃ d ∈ C m, Commute d b ∧ ∀ N : Subgroup H, N.Normal → d ∈ N → N = ⊤

variable {F V G H : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]

/-- The vectors fixed by `ι(H)`. -/
def inv (ρ : Representation F G V) (ι : H →* G) : Submodule F V where
  carrier := {x | ∀ g, ρ (ι g) x = x}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  smul_mem' c _ ha g := by rw [map_smul, ha g]

theorem mem_inv {ρ : Representation F G V} {ι : H →* G} {x : V} :
    x ∈ inv ρ ι ↔ ∀ g, ρ (ι g) x = x := Iff.rfl

/-- Elements of `H` acting trivially modulo invariants on the whole orbit of `w`. -/
def kerMod (ρ : Representation F G V) (ι : H →* G) (w : V) : Subgroup H where
  carrier := {d | ∀ g, ρ (ι d) (ρ (ι g) w) - ρ (ι g) w ∈ inv ρ ι}
  one_mem' g := by simp
  mul_mem' {d e} hd he g := by
    have h1 := hd (e * g)
    rw [map_mul ι e, rep_mul ρ (ι e)] at h1
    rw [map_mul, rep_mul, ← sub_add_sub_cancel]
    exact add_mem h1 (he g)
  inv_mem' {d} hd g := by
    have h1 := neg_mem (hd (d⁻¹ * g))
    rw [map_mul ι, rep_mul ρ (ι d⁻¹), map_inv ι, ρ.self_inv_apply, neg_sub] at h1
    rwa [map_inv]

instance (ρ : Representation F G V) (ι : H →* G) (w : V) : (kerMod ρ ι w).Normal :=
  ⟨fun d hd k g => by
    have h1 := hd (k⁻¹ * g)
    have h2 : ρ (ι (k * d * k⁻¹)) (ρ (ι g) w) - ρ (ι g) w =
        ρ (ι k) (ρ (ι d) (ρ (ι (k⁻¹ * g)) w) - ρ (ι (k⁻¹ * g)) w) := by
      simp only [map_mul, map_inv, mul_apply_eq_comp, map_sub, ρ.self_inv_apply]
    rw [h2, h1 (k)]
    exact h1⟩

namespace Loc

variable (L : Loc H) (ρ : Representation F G V) (ι : H →* G)

/-- Every vector is fixed by some congruence subgroup. -/
def Smooth : Prop := ∀ x : V, ∃ m, ∀ g ∈ L.C m, ρ (ι g) x = x

variable {L ρ ι}

theorem mem_inv_of_pow (hs : L.Smooth ρ ι) {x : V} {i : ℕ} (hi : 1 ≤ i)
    (hx : ρ (ι (L.b ^ i)) x = x) : x ∈ inv ρ ι := by
  obtain ⟨m, hm⟩ := hs x
  have := L.top_of_pow ((stab ρ x).comap ι) m i hm hi hx
  exact fun g => (this ▸ Subgroup.mem_top g : g ∈ (stab ρ x).comap ι)

theorem aperiodic [Finite F] (hs : L.Smooth ρ ι) : Aperiodic (ρ (ι L.b)) (inv ρ ι) where
  stable x hx := by rw [hx]; exact hx
  inj x hx := by
    have : x = ρ (ι L.b) x := by
      conv_lhs => rw [← ρ.inv_self_apply (ι L.b) x, ← map_inv, hx]
    rwa [this]
  per x i hi hx := by
    rw [← map_pow, ← map_pow] at hx
    set c := L.b ^ i
    set δ := ρ (ι c) x - x with hδ
    have key : ∀ j : ℕ, ρ (ι (c ^ j)) x - x = j • δ := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : ρ (ι c) (ρ (ι (c ^ j)) x - x) = ρ (ι (c ^ j)) x - x := by
          rw [ih, map_nsmul, hx c]
        rw [map_sub] at h1
        rw [pow_succ', map_mul, rep_mul, succ_nsmul, ← ih, ← h1, hδ]; abel
    obtain ⟨l, hl⟩ := CharP.exists F
    have hl0 : 0 < l := Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite F l)
    refine mem_inv_of_pow hs (i := i * l) (Nat.mul_pos hi hl0) ?_
    have := key l
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F l, zero_smul, sub_eq_zero] at this
    rwa [pow_mul]

/-- **Lemma 20(c).** Any monotone exhaustion of the cyclic module generated by a
non-invariant vector, on which `b` advances by one step, grows superlinearly. -/
theorem growth [Finite F] (hs : L.Smooth ρ ι) {w : V} (hw : w ∉ inv ρ ι)
    (Z : ℕ → Submodule F V) [∀ n, FiniteDimensional F (Z n)] (hmono : Monotone Z)
    (hstep : ∀ n, ∀ x ∈ Z n, ρ (ι L.b) x ∈ Z (n + 1))
    (hex : ∀ g, ∃ n, ρ (ι g) w ∈ Z n) (s : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → s * (n + 1) ≤ finrank F (Z n) := by
  classical
  have hap := aperiodic hs
  refine hap.growth Z hmono hstep (spanOf ρ (Set.range ι) w) (fun x hx => ?_) (fun T hT => ?_) s
  · have : spanOf ρ (Set.range ι) w ≤ ⨆ n, Z n :=
      spanOf_le (by rintro _ ⟨g, rfl⟩; obtain ⟨n, hn⟩ := hex g; exact mem_iSup_of_mem n hn)
    exact (mem_iSup_of_directed Z hmono.directed_le).1 (this hx)
  · choose m hm using hs
    obtain ⟨d, hd, hdb, hdt⟩ := L.tor (T.sup m)
    refine ⟨ρ (ι d), fun x => ?_, fun x hx => by rw [hx]; exact hx, fun t ht => ?_, fun h => ?_⟩
    · rw [← rep_mul, ← rep_mul, ← map_mul, ← map_mul, hdb.eq]
    · rw [hm t d (L.anti (le_sup (f := m) ht) hd), sub_self]; exact zero_mem _
    · have htop : kerMod ρ ι w = ⊤ := hdt _ inferInstance fun g => h _ (mem_spanOf ⟨g, rfl⟩)
      have := (htop ▸ Subgroup.mem_top L.b : L.b ∈ kerMod ρ ι w) 1
      simp only [map_one, one_apply_eq_self] at this
      exact hw (hap.per w 1 le_rfl (by rwa [pow_one]))

end Loc

/-- How the local group sits in the ambient group. -/
structure Amb (L : Loc H) (ι : H →* G) (Kc R : Subgroup G) : Prop where
  le : R ≤ Kc
  lift : ∀ g ∈ L.C 0, ι g ∈ Kc
  split : ∀ k ∈ Kc, ∃ g ∈ L.C 0, ∃ r ∈ R, k = ι g * r
  comm : ∀ r ∈ R, ∀ g, Commute (ι g) r

/-- A seed at one place: a vector moved by `H`, fixed by `C m₀` and by a subgroup `U ≤ R`
of finite index normalized by `R`. -/
structure Seed (L : Loc H) (ρ : Representation F G V) (ι : H →* G) (R : Subgroup G) where
  w : V
  moved : w ∉ inv ρ ι
  m₀ : ℕ
  pos : 1 ≤ m₀
  fix : ∀ g ∈ L.C m₀, ρ (ι g) w = w
  U : Subgroup G
  U_le : U ≤ R
  U_norm : ∀ r ∈ R, ∀ u ∈ U, r⁻¹ * u * r ∈ U
  U_fix : ∀ u ∈ U, ρ u w = w
  reps : Finset G
  reps_mem : ∀ t ∈ reps, t ∈ R
  reps_cover : ∀ r ∈ R, ∃ t ∈ reps, t⁻¹ * r ∈ U

variable {L : Loc H} {ρ : Representation F G V} {ι : H →* G} {Kc R : Subgroup G}

/-- The group elements spanning the window. -/
def elems (L : Loc H) (ι : H →* G) (Kc : Subgroup G) (n : ℕ) : Set G :=
  {a | ∃ k ∈ Kc, ∃ g ∈ L.ball n, a = k * ι g}

namespace Seed

variable (S : Seed L ρ ι R)

/-- The window `Y(n)`. -/
def win (Kc : Subgroup G) (n : ℕ) : Submodule F V := spanOf ρ (elems L ι Kc n) S.w

theorem mem_win {n : ℕ} {k : G} (hk : k ∈ Kc) {g : H} (hg : g ∈ L.ball n) :
    ρ (k * ι g) S.w ∈ S.win Kc n := mem_spanOf ⟨k, hk, g, hg, rfl⟩

theorem win_le {n : ℕ} {Z : Submodule F V} (h : ∀ k ∈ Kc, ∀ g ∈ L.ball n, ρ (k * ι g) S.w ∈ Z) :
    S.win Kc n ≤ Z :=
  spanOf_le (by rintro _ ⟨k, hk, g, hg, rfl⟩; exact h k hk g hg)

theorem win_mono : Monotone (S.win Kc) := fun _ _ h =>
  S.win_le fun _ hk _ hg => S.mem_win hk (L.ball_mono h hg)

theorem win_stable (n : ℕ) : Stable ρ Kc (S.win Kc n) :=
  stable_spanOf (by rintro k' hk' _ ⟨k, hk, g, hg, rfl⟩; exact ⟨_, Kc.mul_mem hk' hk, g, hg, by group⟩)

theorem swap (P : Amb L ι Kc R) {r : G} (hr : r ∈ R) (g : H) (x : V) :
    ρ r (ρ (ι g) x) = ρ (ι g) (ρ r x) := by
  rw [← rep_mul, ← rep_mul, (P.comm r hr g).eq]

/-- **Lemma 20(a).** -/
theorem fixes (P : Amb L ι Kc R) {n : ℕ} {h : H} (hh : h ∈ L.C (S.m₀ + 2 * n)) {u : G}
    (hu : u ∈ S.U) {x : V} (hx : x ∈ S.win Kc n) : ρ (ι h * u) x = x := by
  refine mem_fixedBy.1 (S.win_le (Z := fixedBy ρ _) (fun k hk g hg => mem_fixedBy.2 ?_) hx)
  obtain ⟨k₁, hk₁, r, hr, rfl⟩ := P.split k hk
  have hg' := L.ball_mul n k₁ hk₁ g hg
  have h1 := S.fix _ (L.inter _ n S.pos _ hg' h hh)
  have h2 := S.U_norm r hr u hu
  have e1 : ρ (ι k₁ * r * ι g) S.w = ρ (ι (k₁ * g)) (ρ r S.w) := by
    rw [rep_mul, rep_mul, swap P hr, map_mul, rep_mul]
  have e2 : ι h * ι (k₁ * g) = ι (k₁ * g) * ι ((k₁ * g)⁻¹ * h * (k₁ * g)) := by
    rw [← map_mul, ← map_mul]; congr 1; group
  have e3 : u * r = r * (r⁻¹ * u * r) := by group
  rw [e1, rep_mul, swap P (S.U_le hu), ← rep_mul ρ u, e3, rep_mul ρ r, S.U_fix _ h2,
    ← rep_mul ρ (ι h), e2, rep_mul ρ _ (ι (_ * _ * _)), ← swap P hr _ S.w, h1]

/-- Every spanning vector is `ι h * u * t * ι (t₁ * b^i * t₂) w` with `h ∈ C c`, `u ∈ U`. -/
theorem reduce (P : Amb L ι Kc R) {c : ℕ} {T₁ T₂ : Finset H}
    (hT₁ : ∀ k ∈ L.C 0, ∃ t ∈ T₁, k * t⁻¹ ∈ L.C c)
    (hT₂ : ∀ k ∈ L.C 0, ∃ t ∈ T₂, t⁻¹ * k ∈ L.C S.m₀) {n : ℕ} {k : G} (hk : k ∈ Kc) {g : H}
    (hg : g ∈ L.ball n) :
    ∃ h ∈ L.C c, ∃ u ∈ S.U, ∃ t ∈ S.reps, ∃ t₁ ∈ T₁, ∃ i ≤ n, ∃ t₂ ∈ T₂,
      ρ (k * ι g) S.w = ρ (ι h * u) (ρ (t * ι (t₁ * L.b ^ i * t₂)) S.w) := by
  obtain ⟨k₀, hk₀, r, hr, rfl⟩ := P.split k hk
  obtain ⟨i, hi, k₁, hk₁, k₂, hk₂, rfl⟩ := L.decomp n g hg
  obtain ⟨t₁, ht₁, h1⟩ := hT₁ _ ((L.C 0).mul_mem hk₀ hk₁)
  obtain ⟨t₂, ht₂, h2⟩ := hT₂ _ hk₂
  obtain ⟨t, ht, h3⟩ := S.reps_cover r hr
  have h4 : r * t⁻¹ ∈ S.U := by
    have := S.U_norm _ (R.inv_mem (S.reps_mem t ht)) _ h3
    convert this using 1; group
  refine ⟨_, h1, _, h4, t, ht, t₁, ht₁, i, hi, t₂, ht₂, ?_⟩
  have e1 : ι k₀ * r * ι (k₁ * L.b ^ i * k₂) =
      ι (k₀ * k₁ * t₁⁻¹) * (r * t⁻¹) * (t * ι (t₁ * L.b ^ i * t₂)) * ι (t₂⁻¹ * k₂) := by
    have c1 := (P.comm r hr (k₀ * k₁ * t₁⁻¹)).eq
    have c2 := (P.comm r hr k₀).eq
    calc ι k₀ * r * ι (k₁ * L.b ^ i * k₂) = r * ι (k₀ * (k₁ * L.b ^ i * k₂)) := by
          rw [c2, map_mul ι k₀, mul_assoc]
      _ = r * ι (k₀ * k₁ * t₁⁻¹) * (ι (t₁ * L.b ^ i * t₂) * ι (t₂⁻¹ * k₂)) := by
          rw [mul_assoc r, ← map_mul, ← map_mul]; congr 2; group
      _ = _ := by rw [← c1]; group
  rw [e1, rep_mul, S.fix _ h2, rep_mul]

theorem cover_left {c : ℕ} {T : Finset H} (hT : ∀ k ∈ L.C 0, ∃ t ∈ T, t⁻¹ * k ∈ L.C c) :
    ∀ k ∈ L.C 0, ∃ t ∈ T, k * t⁻¹ ∈ L.C c := fun k hk => by
  obtain ⟨t, ht, h⟩ := hT k hk
  refine ⟨t, ht, ?_⟩
  have := L.conj _ _ ((L.C 0).inv_mem hk) _ h
  convert this using 1; group

theorem finite_win (P : Amb L ι Kc R) (n : ℕ) : FiniteDimensional F (S.win Kc n) := by
  classical
  obtain ⟨T, hT0, hT⟩ := L.cover (S.m₀ + 2 * n)
  obtain ⟨T₂, hT20, hT₂⟩ := L.cover S.m₀
  refine (finrank_spanOf_le (((S.reps ×ˢ T) ×ˢ (range (n + 1) ×ˢ T₂)).image
    fun p => ρ (p.1.1 * ι (p.1.2 * L.b ^ p.2.1 * p.2.2)) S.w) ?_).1
  rintro _ ⟨k, hk, g, hg, rfl⟩
  obtain ⟨h, hh, u, hu, t, ht, t₁, ht₁, i, hi, t₂, ht₂, e⟩ := S.reduce P (cover_left hT) hT₂ hk hg
  refine mem_image.2 ⟨((t, t₁), (i, t₂)), by simp [ht, ht₁, ht₂, Nat.lt_succ_of_le hi], ?_⟩
  rw [e, S.fixes P hh hu]
  exact S.mem_win (P.le (S.reps_mem t ht)) (L.mk_ball n i hi _ (hT0 _ ht₁) _ (hT20 _ ht₂))

/-- **Lemma 20(c)** for the window. -/
theorem growth [Finite F] (P : Amb L ι Kc R) (hs : L.Smooth ρ ι) (s : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → s * (n + 1) ≤ finrank F (S.win Kc n) := by
  have := S.finite_win P
  refine Loc.growth hs S.moved (S.win Kc) S.win_mono (fun n x hx => ?_) (fun g => ?_) s
  · have : S.win Kc n ≤ (S.win Kc (n + 1)).comap (ρ (ι L.b)) := S.win_le fun k hk g hg => by
      obtain ⟨k₁, hk₁, r, hr, rfl⟩ := P.split k hk
      have := S.mem_win (P.le hr) (L.step n _ (L.ball_mul n k₁ hk₁ g hg))
      rw [mem_comap, ← rep_mul]
      convert this using 3
      rw [map_mul ι L.b, map_mul ι k₁, (P.comm r hr k₁).eq, ← mul_assoc, ← mul_assoc,
        (P.comm r hr L.b).eq, mul_assoc (r * _), mul_assoc r]
    exact this hx
  · obtain ⟨n, hn⟩ := L.exhaust g
    exact ⟨n, by simpa using S.mem_win Kc.one_mem hn⟩

/-- `s` is shallow for the depth `c` with `M` generators: modulo any congruence subgroup,
`C c` is generated by at most `M` commutators `[s, z]` with `z ∈ Kc`. -/
def Generates (L : Loc H) (ι : H →* G) (Kc : Subgroup G) (c M : ℕ) (s : G) : Prop :=
  s ∈ Kc ∧ ∃ Zs : Finset G, Zs.card ≤ M ∧ (∀ z ∈ Zs, z ∈ Kc) ∧
    ∀ (N : Subgroup G) (m : ℕ), (∀ g ∈ L.C m, ι g ∈ N) → (∀ z ∈ Zs, comm s z ∈ N) →
      ∀ g ∈ L.C c, ι g ∈ N

/-- **Lemma 20(d)**, explicit form. -/
theorem finrank_le (P : Amb L ι Kc R) (c M : ℕ) : ∃ A : ℕ, ∀ n s, Generates L ι Kc c M s →
    finrank F (S.win Kc n) ≤ 2 * M * dispRank ρ (S.win Kc n) s + A * (n + 1) := by
  classical
  obtain ⟨T, hT0, hT⟩ := L.cover c
  obtain ⟨T₂, hT20, hT₂⟩ := L.cover S.m₀
  refine ⟨S.reps.card * T.card * T₂.card, fun n s ⟨hs, Zs, hM, hZs, hgen⟩ => ?_⟩
  have := S.finite_win P n
  let N : Subgroup G := (L.C c).map ι
  let A := ((S.reps ×ˢ T) ×ˢ (range (n + 1) ×ˢ T₂)).image
    fun p => ρ (p.1.1 * ι (p.1.2 * L.b ^ p.2.1 * p.2.2)) S.w
  have hA : S.win Kc n ≤ aug ρ (S.win Kc n) N ⊔ span F (A : Set V) := S.win_le fun k hk g hg => by
    obtain ⟨h, hh, u, hu, t, ht, t₁, ht₁, i, hi, t₂, ht₂, e⟩ :=
      S.reduce P (cover_left hT) hT₂ hk hg
    have hy := S.mem_win (P.le (S.reps_mem t ht)) (L.mk_ball n i hi _ (hT0 _ ht₁) _ (hT20 _ ht₂))
    have hfix := S.fixes P ((L.C _).one_mem) hu hy
    rw [map_one, one_mul] at hfix
    rw [e, rep_mul ρ (ι h), hfix, ← sub_add_cancel (ρ (ι h) _) (ρ (t * _) S.w)]
    exact add_mem_sup (sub_mem_aug (N := N) ⟨h, hh, rfl⟩ hy)
      (subset_span (mem_image.2 ⟨((t, t₁), (i, t₂)), by simp [ht, ht₁, ht₂, Nat.lt_succ_of_le hi],
        rfl⟩))
  have key := finrank_le_of_comm (S.win_stable n) hs Zs hZs (N := N) (fun Q hQ hc => by
    rintro _ ⟨g, hg, rfl⟩
    refine hgen Q (S.m₀ + 2 * n) (fun g hg => hQ _ (P.lift g (L.anti (Nat.zero_le _) hg))
      fun x hx => ?_) hc g hg
    simpa using S.fixes P hg S.U.one_mem hx) A hA
  have hcard : A.card ≤ S.reps.card * T.card * T₂.card * (n + 1) := by
    refine card_image_le.trans (le_of_eq ?_)
    simp only [card_product, card_range]; ring
  have : 2 * Zs.card * dispRank ρ (S.win Kc n) s ≤ 2 * M * dispRank ρ (S.win Kc n) s := by gcongr
  omega

/-- **Lemma 20(d).** For large `n` every shallow element displaces a fixed proportion of
the window. -/
theorem le_dispRank [Finite F] (P : Amb L ι Kc R) (hs : L.Smooth ρ ι) (c M : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ s, Generates L ι Kc c M s →
      finrank F (S.win Kc n) ≤ (4 * M + 1) * dispRank ρ (S.win Kc n) s := by
  obtain ⟨A, hA⟩ := S.finrank_le P c M
  obtain ⟨n₀, hn₀⟩ := S.growth P hs (2 * A)
  refine ⟨n₀, fun n hn s hgen => ?_⟩
  have h1 := hA n s hgen
  have h2 := hn₀ n hn
  nlinarith

end Seed

end AbelianLayer
