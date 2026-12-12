module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

/-!
# Weights

* `X.Weights h`: a weakening of `X.GoodWeights h`, asking just
  exhaustiveness instead of `IsMHS`. Stable under subquotients
  and extensions in order of increasing weights (given exhaustiveness).
* `Subquotient.of_W_le_range`, `Subquotient.of_ker_le_W`: lemmas for
  subquotients with weights in a range.
* `Weights.exists_sub`, `Weights.exists_quot`, `Weights.exists_ses`,
  `Weights.induction`: cutting and inducting with the weight filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open Function (Exact Injective Surjective)

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I} {w v : ℤ}
variable {n m l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l]
variable {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I l}
variable {f : Matrix m n ℂ} {g : Matrix l m ℂ}

/-- Exhaustive h-action with weights filtering by subobjects. -/
structure Weights (X : RSys K I n) (h : HT → I) : Prop where
  exhausts : X.Exhausts h
  isSub_W (w : ℤ) : X.IsSub (X.W h w)

lemma Exhausts.exists_W_top (hx : X.Exhausts h) : ∃ w, X.W h w = ⊤ := by
  obtain ⟨w, hw⟩ := ((finite_hodgeSpace (X.T ∘ h)).image (fun i => i.1 + i.2)).bddAbove
  refine ⟨w, top_unique <| hx.ge.trans <| iSup_le fun i => ?_⟩
  by_cases hi : X.hodgePiece h i = ⊥
  · exact hi.trans_le bot_le
  exact le_iSup₂_of_le i (hw ⟨i, hi, rfl⟩) le_rfl

lemma exists_W_bot (X : RSys K I n) (h : HT → I) : ∃ w, X.W h w = ⊥ := by
  obtain ⟨w, hw⟩ := ((finite_hodgeSpace (X.T ∘ h)).image (fun i => i.1 + i.2)).bddBelow
  refine ⟨w - 1, eq_bot_iff.mpr (iSup₂_le fun i hi => ?_)⟩
  by_contra! hn
  have : w ≤ i.1 + i.2 := hw ⟨i, fun e => hn e.le, rfl⟩
  omega

lemma Exhausts.exists_min_W (hx : X.Exhausts h)
    (S : Submodule ℂ (n → ℂ)) (hne : S ≠ ⊥) :
    ∃ w, S ≤ X.W h w ∧ ¬ S ≤ X.W h (w-1) := by
  obtain ⟨a, ha⟩ := hx.exists_W_top
  obtain ⟨b, hb⟩ := X.exists_W_bot h
  have hb' : ∀ w, S ≤ X.W h w → b ≤ w := by
    intro w hw
    by_contra! e
    exact hne (eq_bot_iff.mpr <| hw.trans <| (X.mono_W h e.le).trans hb.le)
  obtain ⟨w, hw, hw'⟩ := Int.exists_least_of_bdd ⟨b, hb'⟩ ⟨a, ha.ge.trans' le_top⟩
  exact ⟨w, hw, fun h => (sub_lt_self w one_pos).not_ge (hw' _ h)⟩

lemma PureWeight.W_top (hwt : X.PureWeight h w) (hx : X.Exhausts h) :
    X.W h w = ⊤ :=
  hwt.W_eq_top_of_exhaustive hx

lemma PureWeight.weights (hwt : X.PureWeight h w) (hx : X.Exhausts h) :
    X.Weights h where
  exhausts := hx
  isSub_W v := by
    rcases lt_or_ge v w with hv|hv
    · rw [hwt.W_eq_bot hv]
      exact X.isSub_bot
    · rw [top_unique ((hwt.W_top hx).ge.trans (X.mono_W h hv))]
      exact X.isSub_top

lemma pureWeight_of_isEmpty [IsEmpty n] : X.PureWeight h w := by
  intro z
  exact Subsingleton.elim _ _

namespace Weights

lemma of_mono (hy : Y.Weights h) (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Weights h where
  exhausts := hy.exhausts.of_mono hf hi
  isSub_W w := by
    rw [← hf.comap_W_of_mono (hy.exhausts.of_mono hf hi) hi]
    exact (hy.isSub_W w).comap hf

lemma of_epi (hx : X.Weights h) (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Weights h where
  exhausts := hx.exhausts.of_epi hf hs
  isSub_W w := by
    rw [← hf.map_W_of_epi hx.exhausts hs]
    exact (hx.isSub_W w).map hf

lemma subquotient (hy : Y.Weights h) (hs : X.Subquotient Y) :
    X.Weights h := by
  obtain ⟨_, _, _, _, hf, hi, hg, hsurj⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hsurj

end Weights

namespace IsHom

lemma range_le_W (hf : X.IsHom Y f) (hw : X.W h w = ⊤) :
    f.mulVecLin.range ≤ Y.W h w := by
  rw [← Submodule.map_top, ← hw]
  exact hf.map_W_le h w

lemma W_le_ker (hf : X.IsHom Y f) (hw : Y.W h w = ⊥) :
    X.W h w ≤ f.mulVecLin.ker := by
  rw [← Submodule.comap_bot, ← hw]
  exact Submodule.map_le_iff_le_comap.mp (hf.map_W_le h w)

lemma comap_W (hf : X.IsHom Y f) (hx : X.Exhausts h) (w : ℤ) :
    (Y.W h w).comap f.mulVecLin = X.W h w ⊔ f.mulVecLin.ker := by
  have he : f.mulVecLin.range.comap f.mulVecLin = ⊤ := top_unique fun x _ => ⟨x, rfl⟩
  rw [← Submodule.comap_map_eq, hf.strict_W hx, Submodule.comap_inf, he, inf_top_eq]

end IsHom

lemma range_eq_W_of_exact (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊤) (hzw : Z.W h w = ⊥) :
    f.mulVecLin.range = Y.W h w :=
  le_antisymm (hf.range_le_W hxw)
    ((hg.W_le_ker hzw).trans (mat_exact_iff.mp he).le)

lemma W_top_of_exact (hy : Y.Exhausts h) (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊤) (hzw : Z.W h w = ⊤) :
    Y.W h w = ⊤ := by
  have t := hg.comap_W hy w
  rwa [hzw, Submodule.comap_top, mat_exact_iff.mp he,
    sup_eq_left.mpr (hf.range_le_W hxw), eq_comm] at t

lemma W_bot_of_exact (hx : X.Exhausts h) (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊥) (hzw : Z.W h w = ⊥) :
    Y.W h w = ⊥ := by
  have t := hf.strict_W hx w
  rwa [hxw, Submodule.map_bot, ← mat_exact_iff.mp he,
    inf_eq_left.mpr (hg.W_le_ker hzw), eq_comm] at t

/-- Increasing weights extension. -/
lemma Weights.of_exact (hx : X.Weights h) (hz : Z.Weights h)
    (hy : Y.Exhausts h) (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊤) (hzw : Z.W h w = ⊥) :
    Y.Weights h where
  exhausts := hy
  isSub_W v := by
    have hr := range_eq_W_of_exact hf hg he hxw hzw
    rcases le_total v w with hv|hv
    · have s := (hx.isSub_W v).map hf
      rwa [hf.strict_W hx.exhausts, hr, inf_eq_left.mpr (Y.mono_W h hv)] at s
    · have s := (hz.isSub_W v).comap hg
      rwa [hg.comap_W hy, mat_exact_iff.mp he, hr, sup_eq_left.mpr (Y.mono_W h hv)] at s

namespace Subquotient

lemma of_range_le_mono {a} (hf : X.IsHom Y f) (ha : Z.IsHom Y a)
    (hi : Injective a.mulVec)
    (hr : a.mulVecLin.range ≤ f.mulVecLin.range) :
    Z.Subquotient X := by
  obtain ⟨_, _, _, _, hp, hp', hj, hj', rfl⟩ := hf.exists_factor
  rw [mat_range_mul, (mat_range_eq_top _).mpr hp', Submodule.map_top] at hr
  obtain ⟨_, hg, rfl⟩ := hj.lift hj' ha hr
  exact .of_epi_mono hp hp' hg (minj_of_mul hi)

lemma of_ker_le_epi {a} (hg : Y.IsHom Z g) (ha : Y.IsHom X a)
    (hs : Surjective a.mulVec)
    (hk : g.mulVecLin.ker ≤ a.mulVecLin.ker) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hp, hp', hj, hj', rfl⟩ := hg.exists_factor
  rw [mat_ker_mul, (mat_ker_eq_bot _).mpr hj', Submodule.comap_bot] at hk
  obtain ⟨_, hf, rfl⟩ := hp.desc hp' ha hk
  exact .of_mono_epi hj hj' hf (msurj_of_mul hs)

/-- If a map's range covers weights ≤ w of Y, then any subquotient of Y
of weights ≤ w is also a subquotient of the source. -/
lemma of_W_le_range (hs : Z.Subquotient Y) (hy : Y.Exhausts h)
    (hf : X.IsHom Y f) (hr : Y.W h w ≤ f.mulVecLin.range)
    (hw : Z.W h w = ⊤) :
    Z.Subquotient X := by
  obtain ⟨_, _, _, _, hp, hp', ha, hi⟩ := subquotient_iff_epi_mono.mp hs
  refine of_range_le_mono (hp.comp hf) ha hi ((ha.range_le_W hw).trans ?_)
  rw [mat_range_mul, ← hp.map_W_of_epi hy hp']
  exact Submodule.map_mono hr

lemma of_ker_le_W (hs : X.Subquotient Y) (hy : Y.Exhausts h)
    (hg : Y.IsHom Z g) (hk : g.mulVecLin.ker ≤ Y.W h w)
    (hw : X.W h w = ⊥) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hj, hj', ha, ha'⟩ := hs
  refine of_ker_le_epi (hg.comp hj) ha ha' (le_trans ?_ (ha.W_le_ker hw))
  rw [mat_ker_mul, ← hj.comap_W_of_mono (hy.of_mono hj hj') hj']
  exact Submodule.comap_mono hk

lemma W_top (hs : X.Subquotient Y) (hy : Y.Exhausts h)
    (hw : Y.W h w = ⊤) : X.W h w = ⊤ := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := hs
  have hx := hy.of_mono hj hj'
  rw [← hp.map_W_of_epi hx hp', ← hj.comap_W_of_mono hx hj', hw, Submodule.comap_top,
    Submodule.map_top, (mat_range_eq_top _).mpr hp']

lemma W_bot (hs : X.Subquotient Y) (hy : Y.Exhausts h)
    (hw : Y.W h w = ⊥) : X.W h w = ⊥ := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := hs
  have hx := hy.of_mono hj hj'
  rw [← hp.map_W_of_epi hx hp', ← hj.comap_W_of_mono hx hj', hw, Submodule.comap_bot,
    (mat_ker_eq_bot _).mpr hj', Submodule.map_bot]

end Subquotient

namespace Weights

lemma exists_sub (hx : X.Weights h) (w : ℤ) :
    ∃ (a : FI) (Y : RSys K I a) (f : _), Y.IsHom X f ∧ Injective f.mulVec ∧
      f.mulVecLin.range = X.W h w ∧ Y.Weights h ∧ Y.W h w = ⊤ := by
  obtain ⟨a, Y, f, hf, hi, hr⟩ := (hx.isSub_W w).exists_mono
  have hy := hx.of_mono hf hi
  refine ⟨a, Y, f, hf, hi, hr, hy, ?_⟩
  rw [← hf.comap_W_of_mono hy.exhausts hi, ← hr]
  exact top_unique fun x _ => ⟨x, rfl⟩

lemma exists_quot (hx : X.Weights h) (w : ℤ) :
    ∃ (a : FI) (Y : RSys K I a) (f : _), X.IsHom Y f ∧ Surjective f.mulVec ∧
      f.mulVecLin.ker = X.W h w ∧ Y.Weights h ∧ Y.W h w = ⊥ := by
  obtain ⟨a, Y, f, hf, hs, hk⟩ := (hx.isSub_W w).exists_epi
  refine ⟨a, Y, f, hf, hs, hk, hx.of_epi hf hs, ?_⟩
  rw [← hf.map_W_of_epi hx.exhausts hs, eq_bot_iff,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, hk]

lemma exists_pure_quot (hx : X.Weights h) (hw : X.W h w = ⊤) :
    ∃ (a : FI) (Y : RSys K I a) (f : _), X.IsHom Y f ∧ Surjective f.mulVec ∧
      f.mulVecLin.ker = X.W h (w-1) ∧ Y.Weights h ∧ Y.PureWeight h w := by
  obtain ⟨a, Y, f, hf, hs, hk, hy, hyw⟩ := hx.exists_quot (w-1)
  exact ⟨a, Y, f, hf, hs, hk, hy,
    pureWeight_of_W hyw ((Subquotient.of_epi hf hs).W_top hx.exhausts hw)⟩

lemma exists_ses (hy : Y.Weights h) (hn : ¬ ∃ w, Y.PureWeight h w) :
    ∃ (w : ℤ) (a b : FI) (X : RSys K I a) (Z : RSys K I b) (f : _) (g : _),
      X.IsHom Y f ∧ Y.IsHom Z g ∧ Injective f.mulVec ∧ Surjective g.mulVec ∧
      Exact f.mulVec g.mulVec ∧
      Nonempty a ∧ Nonempty b ∧
      Fintype.card a < Fintype.card m ∧ Fintype.card b < Fintype.card m ∧
      X.W h (w-1) = ⊤ ∧ Z.PureWeight h w := by
  cases isEmpty_or_nonempty m
  · exact (hn ⟨0, pureWeight_of_isEmpty⟩).elim
  obtain ⟨w, hw, hlo⟩ := hy.exhausts.exists_min_W ⊤ top_ne_bot
  obtain ⟨a, X, f, hf, hi, hr, _, hxw⟩ := hy.exists_sub (w-1)
  obtain ⟨b, Z, g, hg, hs, hk, _, hzw⟩ := hy.exists_pure_quot (top_unique hw)
  have ha : Nonempty a := by
    by_contra! h
    exact hn ⟨w, pureWeight_of_W
      (hr.symm.trans (LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)))
      (top_unique hw)⟩
  have hb : Nonempty b := by
    by_contra! h
    rw [← hk, LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)] at hlo
    exact hlo le_rfl

  have e : Fintype.card b + Fintype.card a = Fintype.card m := by
    rw [← (injective_mulVec_iff_rank f).mp hi, ← (surjective_mulVec_iff_rank g).mp hs]
    unfold Matrix.rank
    rw [hr, ← hk, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  exact ⟨w, a, b, X, Z, f, g, hf, hg, hi, hs, mat_exact_iff.mpr (hk.trans hr.symm), ha, hb,
    e ▸ Nat.lt_add_of_pos_left Fintype.card_pos,
    e ▸ Nat.lt_add_of_pos_right Fintype.card_pos, hxw, hzw⟩

/-- Induction on X with good weights. It suffices to handle
pure subquotients of X, and extensions. -/
lemma induction (hx : X.Weights h) (P : Pred K I)
    (pure : ∀ (w : ℤ) (a : FI) (A : RSys K I a), A.Subquotient X → A.PureWeight h w → P A)
    (ses : ∀ (w : ℤ) (a b c : FI) (A : RSys K I a) (B : RSys K I b) (C : RSys K I c)
      (f : _) (g : _), A.IsHom B f → B.IsHom C g →
      Injective f.mulVec → Surjective g.mulVec → Exact f.mulVec g.mulVec →
      A.W h (w-1) = ⊤ → C.PureWeight h w → B.Subquotient X → P A → P C → P B) :
    P X := by
  suffices ∀ d (b : FI) (B : RSys K I b), Fintype.card b = d → B.Subquotient X → P B from
    this _ (.of n) X rfl (.refl X)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rintro b B rfl hB
    by_cases h : ∃ w, B.PureWeight h w
    · obtain ⟨w, hw⟩ := h
      exact pure w b B hB hw
    obtain ⟨w, a, c, A, C, f, g, hf, hg, hi, hs, he, _, _, ha, _, hAw, hCw⟩ :=
      (hx.subquotient hB).exists_ses h
    exact ses w a b c A B C f g hf hg hi hs he hAw hCw hB
      (ih _ ha a A rfl ((Subquotient.of_mono hf hi).trans hB))
      (pure w c C ((Subquotient.of_epi hg hs).trans hB) hCw)

end Weights
end OAI.NumberTheory.Transcendence.Groups.RSys
