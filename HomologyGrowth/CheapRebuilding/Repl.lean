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

public import HomologyGrowth.CheapRebuilding.Ind

@[expose] public section

/-!
# Projective replacement
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

variable {B C : Type} {G : Type} [Group G]

namespace Cx
variable {X Y P : Cx G}

/-- The mapping cone of `f : P → Y`. -/
abbrev cone (P Y : Cx G) (f : Mp P.B Y.B) : Cx G :=
  ⟨P.B ⊕ Y.B, P.A.sum Y.A, Sum.elim (fun b => P.deg b + 1) Y.deg, (splSum P.B Y.B).cone P.d Y.d f⟩

abbrev cfst (P Y : Cx G) : Mp (P.B ⊕ Y.B) P.B := (splSum P.B Y.B).fst
abbrev csnd (P Y : Cx G) : Mp (P.B ⊕ Y.B) Y.B := (splSum P.B Y.B).snd

def mk2 (a : Ch B) (b : Ch C) : Ch (B ⊕ C) := push Sum.inl a + push Sum.inr b

@[simp] theorem fst_mk2 (a : Ch B) (b : Ch C) : (splSum B C).fst (mk2 a b) = a := by
  rw [mk2, map_add, fst_inl', fst_inr', add_zero]
@[simp] theorem snd_mk2 (a : Ch B) (b : Ch C) : (splSum B C).snd (mk2 a b) = b := by
  rw [mk2, map_add, snd_inl', snd_inr', zero_add]
theorem sum_ext {c c' : Ch (B ⊕ C)} (h1 : (splSum B C).fst c = (splSum B C).fst c')
    (h2 : (splSum B C).snd c = (splSum B C).snd c') : c = c' := (splSum B C).ext h1 h2

@[simp] theorem fst_cone' (f : Mp P.B Y.B) (c : Ch (P.B ⊕ Y.B)) :
    (splSum P.B Y.B).fst ((cone P Y f).d c) = -P.d ((splSum P.B Y.B).fst c) :=
  (splSum P.B Y.B).fst_cone _ _ _ c
@[simp] theorem snd_cone' (f : Mp P.B Y.B) (c : Ch (P.B ⊕ Y.B)) :
    (splSum P.B Y.B).snd ((cone P Y f).d c) =
      f ((splSum P.B Y.B).fst c) + Y.d ((splSum P.B Y.B).snd c) :=
  (splSum P.B Y.B).snd_cone _ _ _ c

theorem supp_sum {p : B ⊕ C → Prop} {c : Ch (B ⊕ C)} :
    Supp p c ↔ Supp (fun b => p (.inl b)) ((splSum B C).fst c) ∧
      Supp (fun b => p (.inr b)) ((splSum B C).snd c) := (splSum B C).supp_iff

theorem hm_cone {f : Mp P.B Y.B} {r : ℕ} {a : Ch P.B} {b : Ch Y.B} (ha : P.Hm r a)
    (hb : Y.Hm (r + 1) b) : (cone P Y f).Hm (r + 1) (mk2 a b) :=
  supp_sum.2 ⟨by rw [fst_mk2]; exact Supp.mono ha fun _ h => congrArg (· + 1) h,
    by rw [snd_mk2]; exact hb⟩

theorem hm_cone0 {f : Mp P.B Y.B} {r : ℕ} {b : Ch Y.B} (hb : Y.Hm r b) :
    (cone P Y f).Hm r (mk2 0 b) :=
  supp_sum.2 ⟨by rw [fst_mk2]; exact Supp.zero, by rw [snd_mk2]; exact hb⟩

theorem hm_cone_fst {f : Mp P.B Y.B} {r : ℕ} {c : Ch (P.B ⊕ Y.B)}
    (h : (cone P Y f).Hm (r + 1) c) : P.Hm r (cfst P Y c) :=
  (supp_sum.1 h).1.mono fun _ h => Nat.succ.inj h
theorem hm_cone_fst0 {f : Mp P.B Y.B} {c : Ch (P.B ⊕ Y.B)}
    (h : (cone P Y f).Hm 0 c) : cfst P Y c = 0 :=
  (supp_sum.1 h).1.eq_zero fun _ h => Nat.succ_ne_zero _ h
theorem hm_cone_snd {f : Mp P.B Y.B} {r : ℕ} {c : Ch (P.B ⊕ Y.B)}
    (h : (cone P Y f).Hm r c) : Y.Hm r (csnd P Y c) := (supp_sum.1 h).2

theorem cone_good (hP : P.Good) (hY : Y.Good) {f : Mp P.B Y.B} (he : Eqv P.A Y.A f)
    (hs : Sh P.deg Y.deg 0 0 f) (hc : ∀ c, Y.d (f c) = f (P.d c)) : (cone P Y f).Good where
  cx := ⟨fun b => supp_sum.2 (by
      rw [fst_cone', snd_cone']
      rcases b with b | b
      · change Supp _ (-P.d ((splSum P.B Y.B).fst (bs ((splSum P.B Y.B).l b)))) ∧
          Supp _ (f ((splSum P.B Y.B).fst (bs ((splSum P.B Y.B).l b))) +
            Y.d ((splSum P.B Y.B).snd (bs ((splSum P.B Y.B).l b))))
        rw [Spl.fst_l, Spl.snd_l, map_zero, add_zero]
        exact ⟨((hP.cx.sh b).mono fun _ h => by change P.deg _ + 1 + 1 = P.deg b + 1 + 0; omega).neg,
          (hs b).mono fun _ h => by change Y.deg _ + 1 = P.deg b + 1 + 0; omega⟩
      · change Supp _ (-P.d ((splSum P.B Y.B).fst (bs ((splSum P.B Y.B).r b)))) ∧
          Supp _ (f ((splSum P.B Y.B).fst (bs ((splSum P.B Y.B).r b))) +
            Y.d ((splSum P.B Y.B).snd (bs ((splSum P.B Y.B).r b))))
        rw [Spl.fst_r, Spl.snd_r, map_zero, map_zero, neg_zero, zero_add]
        exact ⟨Supp.zero, hY.cx.sh b⟩),
    fun c => sum_ext (by simp [hP.cx.sq]) (by simp [hc, hY.cx.sq])⟩
  inv g b := by rcases b with b | b; exacts [congrArg (· + 1) (hP.inv g b), hY.inv g b]
  eqv g c := sum_ext (by simp only [Spl.fst_cone, sum_fst_L, map_neg, hP.eqv g])
    (by simp only [Spl.snd_cone, Spl.fst_cone, sum_fst_L, sum_snd_L, map_add, hY.eqv g, he g])

theorem cone_free {f : Mp P.B Y.B} (hP : ∀ b g, P.A.sm g b = b → g = 1) (hY : Y.Free) :
    (cone P Y f).Free := by
  rintro (b | b) h g e
  exacts [hP b g (Sum.inl.inj e), hY b h g (Sum.inr.inj e)]

theorem sum_fin {A : Act G B} {A' : Act G C} (h : Finite A.Orb) (h' : Finite A'.Orb) :
    Finite (A.sum A').Orb :=
  (A.sum A').finite_orb (J := A.Orb ⊕ A'.Orb) (Sum.map A.out A'.out) (by
    rintro (b | b)
    exacts [⟨.inl (A.orb b), A.tr b, congrArg Sum.inl (A.sm_tr b)⟩,
      ⟨.inr (A'.orb b), A'.tr b, congrArg Sum.inr (A'.sm_tr b)⟩])

theorem cone_aug {f : Mp P.B Y.B} (h : Y.Aug) : (cone P Y f).Aug := by
  obtain ⟨b, hb⟩ := h
  refine ⟨.inr b, hb.1, ?_⟩
  rintro (b' | b') h
  exacts [absurd h (Nat.succ_ne_zero _), congrArg Sum.inr (hb.2 _ h)]

/-! ### Replacement -/

/-- A partial replacement of the `m`-skeleton of `X`, valid up to degree `n`. -/
structure Stage (X Y : Cx G) (m n : ℕ) (q : Mp Y.B X.B) : Prop where
  good : Y.Good
  free : Y.Free
  aug : Y.Aug
  fin : Y.Fin'
  top : Y.Top n
  map : Y.Map X n q
  ov : Over Y X q
  range : ∀ b, Supp (fun x => X.deg x ≤ m) (q (bs b))
  surj : ∀ r ≤ m, ∀ x, X.Hm r x → ∃ y, Y.Hm r y ∧ q y = x
  ker : ∀ r < n, ∀ z, Y.Hm r z → Y.d z = 0 → q z = 0 →
    ∃ c, Y.Hm (r + 1) c ∧ Y.d c = z ∧ q c = 0

theorem Stage.range' {m n : ℕ} {q : Mp Y.B X.B} (h : Stage X Y m n q) (c : Ch Y.B) :
    Supp (fun x => X.deg x ≤ m) (q c) :=
  Supp.map (p := fun _ => True) (fun _ _ => trivial) q fun b _ => h.range b

theorem low_of_top {n : ℕ} (h : X.Top n) (c : Ch X.B) : Low X.deg (n + 1) c :=
  fun b _ => Nat.lt_succ_of_le (h b)

theorem Hm_eq_zero {deg : B → ℕ} {r m : ℕ} {c : Ch B} (h : CheapRebuilding.Hm deg r c)
    (h' : Supp (fun b => deg b ≤ m) c) (hr : m < r) : c = 0 :=
  (Supp.and h h').eq_zero fun _ hh => by omega

/-- Surjectivity onto a degree follows from hitting every basis element. -/
theorem surj_of_bs {deg : B → ℕ} {deg' : C → ℕ} {q : Mp B C} {r r' : ℕ}
    (h : ∀ c, deg' c = r' → ∃ y, CheapRebuilding.Hm deg r y ∧ q y = bs c) {x : Ch C}
    (hx : CheapRebuilding.Hm deg' r' x) : ∃ y, CheapRebuilding.Hm deg r y ∧ q y = x := by
  refine Supp.ind (motive := fun x => ∃ y, CheapRebuilding.Hm deg r y ∧ q y = x) hx
    ⟨0, Supp.zero, map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩; exact ⟨y + y', hy.add hy', map_add _ _ _⟩
  · rintro c a hc; obtain ⟨y, hy, e⟩ := h c hc; exact ⟨a • y, hy.smul a, by rw [map_smul, e]⟩

theorem stage_zero (hX : X.Good) (aX : X.Aug) (n : ℕ) : ∃ q, Stage X (pt G) 0 n q := by
  obtain ⟨v, hv, tv⟩ := aX.exists0 1
  let q : Mp Unit X.B := lin fun _ => v
  have hq : ∀ c, (pt G).Hm 0 c := fun c _ _ => rfl
  have h1 : q (bs ()) = v := by simp [q]
  have ov : Over (pt G) X q := over_of (b := ()) ⟨rfl, fun _ _ => rfl⟩ (by
    change tot (q (bs ())) = 1; rw [h1, tv])
  have sh : Sh (pt G).deg X.deg 0 0 q := sh_of fun b => ⟨0, rfl, by rw [h1]; exact hv⟩
  refine ⟨q, pt_good, fun _ h => absurd rfl h, pt_aug,
    Act.finite_orb _ (fun _ : Unit => ()) fun _ => ⟨(), 1, rfl⟩, fun _ => Nat.zero_le _,
    ⟨eqv_of fun g b => by change q (bs ()) = X.A.L g (q (bs ())); rw [h1, aX.fix0 hX hv], sh, fun c _ => ?_⟩, ov,
    fun b => Supp.mono (sh.hm (r' := 0) (hq (bs b))) fun _ h => h.le, fun r hr x hx => ?_,
    fun r _ z hz _ hqz => ⟨0, Supp.zero, ?_⟩⟩
  · rw [hX.cx.hm0 (sh.hm (hq c))]; simp
  · obtain rfl : r = 0 := by omega
    refine ⟨tot x • bs (), hq _, aX.ext0 (sh.hm (hq _)) hx ?_⟩
    rw [ov _ (hq _)]; simp
  · rw [map_zero]
    exact ⟨(Aug.ext0 pt_aug (hq z) Supp.zero (by rw [← ov z (hq z), hqz]; rfl)).symm, map_zero _⟩

/-- One step of the replacement. `P` resolves the cells of degree `m + 1` of `X` through `ε`,
its cells sitting one degree lower. -/
theorem stage_succ (hX : X.Good) {m n : ℕ} (hmn : m < n) {q : Mp Y.B X.B}
    (S : Stage X Y m n q) (hP : P.Good) (fP : ∀ b g, P.A.sm g b = b → g = 1) (finP : P.Fin')
    (topP : P.Top (n - 1)) (botP : ∀ b, m ≤ P.deg b) {ε : Mp P.B X.B}
    (eε : Eqv P.A X.A ε) (sε : Sh P.deg X.deg 1 0 ε) (rε : ∀ b, X.Hm (m + 1) (ε (bs b)))
    (dε : ∀ c, ε (P.d c) = 0)
    (surjε : ∀ b, X.deg b = m + 1 → ∃ c, P.Hm m c ∧ ε c = bs b)
    (exε : ∀ r, r + 1 < n → m ≤ r → ∀ z, P.Hm r z → P.d z = 0 → ε z = 0 →
      ∃ c, P.Hm (r + 1) c ∧ P.d c = z) :
    ∃ f : Mp P.B Y.B, (∀ c, Y.d (f c) = f (P.d c)) ∧ Eqv P.A Y.A f ∧ Sh P.deg Y.deg 0 0 f ∧
      Stage X (cone P Y f) (m + 1) n (ε ∘ₗ cfst P Y + q ∘ₗ csnd P Y) := by
  have lowP : ∀ c, Low P.deg (n - 1 + 1) c := low_of_top topP
  have rε' : ∀ c, X.Hm (m + 1) (ε c) := fun c =>
    Supp.map (p := fun _ => True) (fun _ _ => trivial) ε fun b _ => rε b
  -- lifting into the skeleton
  let φ : Mp P.B X.B := X.d ∘ₗ ε
  have hφ : P.Map X (n - 1) φ := ⟨hX.eqv.comp eε, (hX.cx.sh.comp sε).congr rfl, fun c _ => by
    simp [φ, hX.cx.sq, dε]⟩
  have ε0 : ∀ r c, r ≠ m → P.Hm r c → ε c = 0 := fun r c hr hc =>
    (Supp.and (sε.hm (r' := r + 1) hc) (rε' c)).eq_zero fun _ h => hr (by omega)
  obtain ⟨f, hf, hqf, -⟩ := exists_liftG False hP S.good hX (fun b _ => fP b) (m' := m)
    ⟨S.map.mono (by omega), fun r _ hr => S.surj r hr, fun r hr => S.ker r (by omega)⟩ hφ
    (fun b hb _ => by
      change X.d (ε (bs b)) = 0; rw [ε0 _ _ (by omega) (hm_bs _ b), map_zero])
    (fun _ => 0) fun _ h => h.1.elim
  have hqf' : ∀ c, q (f c) = X.d (ε c) := fun c => hqf c (lowP c)
  have hfc : ∀ c, Y.d (f c) = f (P.d c) := fun c => hf.comm c (lowP c)
  let Q : Mp (P.B ⊕ Y.B) X.B := ε ∘ₗ cfst P Y + q ∘ₗ csnd P Y
  have hQ : ∀ c, Q c = ε (cfst P Y c) + q (csnd P Y c) := fun _ => rfl
  have hQm : ∀ a b, Q (mk2 a b) = ε a + q b := fun a b => by rw [hQ]; simp
  have disj : ∀ a b, ε a + q b = 0 → ε a = 0 ∧ q b = 0 := fun a b h => by
    have e : ε a = -q b := eq_neg_of_add_eq_zero_left h
    have : ε a = 0 := Hm_eq_zero (rε' a) (e ▸ (S.range' b).neg) (Nat.lt_succ_self m)
    exact ⟨this, by rwa [this, zero_add] at h⟩
  have e1 : Eqv (P.A.sum Y.A) P.A (cfst P Y) := sum_fst_L _ _
  have e2 : Eqv (P.A.sum Y.A) Y.A (csnd P Y) := sum_snd_L _ _
  refine ⟨f, hfc, hf.eqv, hf.sh, {
    good := cone_good hP S.good hf.eqv hf.sh hfc
    free := cone_free fP S.free
    aug := cone_aug S.aug
    fin := sum_fin finP S.fin
    top := ?_, map := ⟨(eε.comp e1).add (S.map.eqv.comp e2), ?_, ?_⟩
    ov := ?_, range := ?_, surj := ?_, ker := ?_ }⟩
  · rintro (b | b)
    · have := topP b; change P.deg b + 1 ≤ n; omega
    · exact S.top b
  · rintro (b | b)
    · change Supp (fun x => X.deg x + 0 = P.deg b + 1 + 0) (Q (bs ((splSum P.B Y.B).l b)))
      rw [hQ]; simp only [cfst, csnd, Spl.fst_l, Spl.snd_l, map_zero, add_zero]
      exact (sε b).mono fun _ h => by omega
    · change Supp (fun x => X.deg x + 0 = Y.deg b + 0) (Q (bs ((splSum P.B Y.B).r b)))
      rw [hQ]; simp only [cfst, csnd, Spl.fst_r, Spl.snd_r, map_zero, zero_add]
      exact S.map.sh b
  · intro c _
    change X.d (Q c) = Q ((cone P Y f).d c)
    rw [hQ, hQ, fst_cone', snd_cone', map_add, map_neg, dε, map_add, hqf',
      S.map.comm _ (low_of_top S.top _)]
    simp
  · intro c hc
    change tot (Q c) = tot c
    rw [hQ, hm_cone_fst0 hc, map_zero, zero_add, S.ov _ (hm_cone_snd hc)]
    conv_rhs => rw [← sum_total c, show (splSum P.B Y.B).fst c = 0 from hm_cone_fst0 hc]
    simp
  · intro b
    change Supp _ (Q (bs b))
    rw [hQ]
    exact (Supp.mono (rε' _) fun _ h => h.le).add ((S.range' _).mono fun _ h => by omega)
  · intro r hr x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hr) with hr | rfl
    · obtain ⟨y, hy, rfl⟩ := S.surj r (by omega) x hx
      exact ⟨mk2 0 y, hm_cone0 hy, (hQm 0 y).trans (by simp)⟩
    · obtain ⟨y, hy, rfl⟩ := surj_of_bs surjε hx
      exact ⟨mk2 y 0, hm_cone hy Supp.zero, (hQm y 0).trans (by simp)⟩
  · intro r hr z hz hd hqz
    change (cone P Y f).d z = 0 at hd
    obtain ⟨h1, h2⟩ := disj _ _ hqz
    have d1 : P.d (cfst P Y z) = 0 := by
      have := congrArg (cfst P Y) hd; rwa [fst_cone', map_zero, neg_eq_zero] at this
    have d2 : f (cfst P Y z) + Y.d (csnd P Y z) = 0 := by
      have := congrArg (csnd P Y) hd; rwa [snd_cone', map_zero] at this
    obtain ⟨a, ha, hda, haE⟩ : ∃ a, P.Hm r a ∧ -P.d a = cfst P Y z ∧ ε a = 0 := by
      rcases r with _ | r
      · exact ⟨0, Supp.zero, by rw [hm_cone_fst0 hz]; simp, map_zero _⟩
      · by_cases hmr : m ≤ r
        · obtain ⟨a, ha, e⟩ := exε r hr hmr _ (hm_cone_fst hz) d1 h1
          exact ⟨-a, ha.neg, by rw [map_neg, neg_neg, e], ε0 _ _ (by omega) ha.neg⟩
        · refine ⟨0, Supp.zero, ?_, map_zero _⟩
          rw [(Supp.eq_zero (hm_cone_fst hz) fun b h => hmr (h ▸ botP b))]; simp
    obtain ⟨c, hc, hdc, hqc⟩ := S.ker r hr (csnd P Y z - f a)
      ((hm_cone_snd hz).sub (hf.sh.hm ha)) (by
        rw [map_sub, hfc, ← sub_eq_zero.2 (eq_neg_of_add_eq_zero_right d2), ← hda, map_neg,
          neg_neg])
      (by rw [map_sub, h2, hqf', haE]; simp)
    refine ⟨mk2 a c, hm_cone ha hc, sum_ext ?_ ?_, (hQm a c).trans (by rw [haE, hqc, add_zero])⟩
    · rw [fst_cone', fst_mk2, hda]
    · rw [snd_cone', fst_mk2, snd_mk2, hdc]; abel
end Cx

end
end CheapRebuilding
