module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Laws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Rank
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift.ShiftMore
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Validity gives laws of scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid

open scoped Ac ENNReal
open FundamentalCurve Filter Topology TimeGroup

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {X Y Z : C}

variable {b : S.Beam} (h : b.Valid)
include h

lemma clear {f : S.A X Y} {g : Mor X Y} (e : S.i.map g = f) :
    b.score.Clear f := b.clear_iff.mpr (e ▸ h.map _)

private lemma neg_le (f : S.A X Y) : b.cost (-f) ≤ b.cost f := by
  have g := h.seq (S.i.map (-aid X)) f
  rwa [h.map, zero_add, S.i.map_neg, S.i.map_aid, Mor.neg_seq, Mor.aid_seq] at g

lemma neg (f : S.A X Y) : b.cost (-f) = b.cost f :=
  (h.neg_le f).antisymm (by simpa using h.neg_le (-f))

omit h in
lemma add_est {x y z : ℝ≥0∞} (H : z ≤ x + y) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    z ≠ ⊤ ∧ z.toReal ≤ x.toReal + y.toReal := by
  have k := ENNReal.add_ne_top.mpr ⟨hx,hy⟩
  rw [← ENNReal.toReal_add hx hy]
  exact ⟨(H.trans_lt (lt_top_iff_ne_top.mpr k)).ne, ENNReal.toReal_mono k H⟩

omit h in
lemma rank_tendsto {ι : Type*} {l : Filter ι} {f : ι → S.A X Y} {g}
    (H : Tendsto (fun i => S.graph (f i)) l (𝓝 (S.graph g))) :
    Tendsto (fun i => S.rank (f i - g)) l (𝓝 0) := by
  have hd := (tendsto_iff_dist_tendsto_zero.mp H).div_const 2
  simpa only [S.dist_graph, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), zero_div] using hd

lemma tendsto (f : S.A X Y) :
    Tendsto (fun z => S.rank (b.tr z f - f)) (𝓝 1) (𝓝 0) := by
  apply rank_tendsto
  have H := (h.cont (S.graph f)).tendsto 1
  rw [b.action.act_one_app] at H
  exact H.congr (fun z => (b.shift z).graph f)

omit h in
lemma tr_one (f : S.A X Y) : b.tr 1 f = f := by
  exact S.graph_inj.mp (((b.shift 1).graph f).symm.trans (b.action.act_one_app _))

omit h in
lemma tr_mul (z w) (f : S.A X Y) :
    b.tr (z * w) f = b.tr w (b.tr z f) := by
  unfold tr
  rw [← S.graph_inj, ← Shift.graph, ← Shift.graph, ← Shift.graph]
  exact b.action.act_mul_app ..

theorem scores : (b.score (X := X) (Y := Y)).Laws where
  rank_nonneg := S.rank_nonneg
  rank_eq_zero {f} := (len_faithful _).rk_eq_zero (f := S.val f)
  rank_neg f := (len _).rk_neg (S.val f)
  rank_add f g := (len _).rk_add_le (S.val f) (S.val g)
  clear_zero := h.clear (S.i.map_zero _ _)
  rat_neg {f} hf := by
    show b.cost (-f) ≠ ⊤; rw [h.neg]; exact hf
  rat_add hf hg := (add_est (h.add ..) hf hg).1
  height_nonneg _ := ENNReal.toReal_nonneg
  height_neg _ := congrArg ENNReal.toReal (h.neg _)
  height_add hf hg := (add_est (h.add ..) hf hg).2
  clear_strict c := ⟨c.rat, fun p => isEmptyElim p⟩
  rat_tr z f hf := by
    show b.cost (b.tr z f) ≠ ⊤
    rw [h.scale]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  rank_tr z _ _ := (b.shift z).rank _
  height_tr z f _ := by
    show (b.cost (b.tr z f)).toReal = _
    rw [h.scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (scale_pos z).le]
  tr_one _ := tr_one _
  tr_mul z w _ _ := tr_mul z w _
  tr_add z _ _ _ _ := (b.shift z).arr_add _ _
  tr_clear z _ c := h.fix z (b.clear_iff.mp c)
  tendsto_tr _ := h.tendsto _
  continuous_q0 _ := continuous_of_discreteTopology
  continuous_q _ := continuous_of_discreteTopology
  depth_zero p := isEmptyElim p
  depth_neg p := isEmptyElim p
  depth_add p := isEmptyElim p
  tan_clear p := isEmptyElim p
  depth_tr p := isEmptyElim p
  tan_tr p := isEmptyElim p
  q_tr p := isEmptyElim p
  clear_tan {p} := isEmptyElim p
  tan_add {p} := isEmptyElim p
  rank_tan {p} := isEmptyElim p
  q_nonneg {p} := isEmptyElim p
  q_mono {p} := isEmptyElim p
  q_le {p} := isEmptyElim p
  q_neg {p} := isEmptyElim p
  q_add {p} := isEmptyElim p
  q_zero_iff {p} := isEmptyElim p
  q_of_nonpos {p} := isEmptyElim p


theorem combo : b.score.Combo b.score b.score
    (fun (f : S.A X Y) (g : S.A Y Z) => f ≫ₐ g) where
  rat hf hg := (add_est (h.seq ..) hf hg).1
  height hf hg := (add_est (h.seq ..) hf hg).2
  rank_left f g := (len _).rk_seq_le_left (S.val f) (S.val g)
  rank_right f g := (len _).rk_seq_le_right (S.val f) (S.val g)
  tr z _ _ _ _ := (b.shift z).arr_seq _ _
  depth p := isEmptyElim p
  tan {p} := isEmptyElim p
  q_left {p} := isEmptyElim p
  q_right {p} := isEmptyElim p

theorem pres (hp : 0 < S.sys.mass Z) :
    b.score.Pres (b.score (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)) (S.sys.mass Z)
      (fun (f : S.A X Y) => f ▷ₐ S.i Z) where
  pos := hp
  rank f := S.rank_amp f Z
  rat_iff {f} := by
    show _ ≠ ⊤ ↔ b.cost f ≠ ⊤
    rw [h.whisker f Z hp]
    exact ⟨fun h₁ h₂ => h₁ (by rw [h₂, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hp).ne']),
      fun hn => ENNReal.mul_ne_top hn ENNReal.ofReal_ne_top⟩
  height {f} _ := by
    show ENNReal.toReal _ = _
    rw [h.whisker f Z hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
  tr z f _ := (b.shift z).whisker f Z
  depth p := isEmptyElim p
  tan {p} := isEmptyElim p
  q {p} := isEmptyElim p

theorem inverse (e : IsoA (S.i X) (S.i Y)) :
    b.score.Inverse b.score e.hom e.inv where
  rat he := by
    show b.cost e.inv ≠ ⊤
    rw [h.inv]; exact he
  height _ := congrArg ENNReal.toReal (h.inv e)
  strictAt {p} := isEmptyElim p
  pole {p} := isEmptyElim p

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid
