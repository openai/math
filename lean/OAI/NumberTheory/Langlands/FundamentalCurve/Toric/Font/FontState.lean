module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawInk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Font.RowPress
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LeafGo
import OAI.NumberTheory.Langlands.SbScoreCoherence
import OAI.NumberTheory.Langlands.Row.GenericMetric
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Generic states as readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

namespace Font
variable {A B C D : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

open EN Real ProbabilityTheory

variable {R : Arith} [Coherent R] [NeutralTensor R] {X Y Z : Reg R}
  [HaveSys] {N : Sky finiteKit R} (G : GLift N) (t : PosReal)

abbrev seat : Press R := press (G.regs t)

def panel (x : State N.gen (letter A)) : Score ((seat G t).page A).Cut :=
  (G.flag t x).toScore

lemma panel_via (e : A ≃ B) (x : State N.gen (letter A)) :
    ((seat G t).via e).iso.score (panel G t x) = panel G t (EN.push (gate e) x) := by
  unfold panel GLift.flag
  rw [Print.map_push]
  exact (Row.toScore_act ..).symm

lemma panel_tensor (x : State N.gen (letter A)) (y : State N.gen (letter B)) :
    ((seat G t).stitch A B).iso.score ((panel G t x).tensor (panel G t y)) =
      panel G t (A := A × B) (x ⊗ₑ y) := by
  symm
  refine (congrArg (fun z => ((G.row t _).toScore z).toScore)
    ((G.gen t).map_tens x y)).trans ?_
  let e := (G.regs t).mulIso (letter A) (letter B)
  refine (Row.toScore_act e _).trans ?_
  exact congrArg (fun z => e.bdlGen.score z.toScore)
    (Row.toScore_mul ((G.gen t) x) ((G.gen t) y))

omit [NeutralTensor R] [HaveSys] in
private lemma iso_score (e : Link X Y) (f : Link Y Z) (F : Score X.Cut) :
    (e ≫ᵢ f).iso.score F = f.iso.score (e.iso.score F) :=
  e.iso.trans_score F _

omit [NeutralTensor R] [HaveSys] in
private lemma iso_inj (e : Link X Y) : Function.Injective e.iso.score := by
  refine Function.LeftInverse.injective (g := e.symm.iso.score) ?_
  intro F
  rw [← iso_score, seq_symm]
  exact IsoA.refl_score F

variable (p : Leaf (seat G t) A X) (q : Leaf (seat G t) B Y)

def showOn (x : State N.gen (letter A)) : Score X.Cut :=
  p.into.symm.iso.score (panel G t x)

lemma into_show (x) : p.into.iso.score (showOn G t p x) = panel G t x := by
  rw [showOn, ← iso_score, symm_seq]
  exact IsoA.refl_score _

lemma shows_go (e : A ≃ B) (x) :
    (p.go q e).iso.score (showOn G t p x) = showOn G t q (EN.push (gate e) x) := by
  apply iso_inj q.into
  rw [← iso_score, Leaf.go_into, iso_score, into_show, into_show, panel_via]

omit [HaveSys] in
private lemma iso_tensor (e : Link X Y) {W} (f : Link Z W)
    (F : Score X.Cut) (G : Score Z.Cut) :
    (e ⊗ᵢ f).iso.score (F.tensor G) = (e.iso.score F).tensor (f.iso.score G) :=
  Score.tensor_nat ..

set_option backward.isDefEq.respectTransparency.types false in
lemma shows_tensor (x y) :
    (showOn G t p x).tensor (showOn G t q y) = showOn G t (p ⊗ₚ q) (x ⊗ₑ y) := by
  apply iso_inj (p ⊗ₚ q).into
  rw [into_show, Leaf.into_prod, iso_score, iso_tensor, into_show, into_show, panel_tensor]

lemma shows_zero : showOn G t p 0 = 0 := by
  rw [showOn, panel, G.flag_zero]
  exact RankHom.mapScore_zero _

lemma shows_d2_sq (x y) :
    (showOn G t p x).d2 (showOn G t p y) ^ 2 = t.val * dist x y ^ 2 := by
  rw [showOn, showOn, IsoA.score, IsoA.score, RankHom.d2_mapScore]
  change (√(1:ℝ) * _) ^ 2 = _
  rw [sqrt_one, one_mul]
  exact G.dist_flag_sq ..

lemma shows_add_zero {x y} (h : interp x y (1/2) = 0) :
    showOn G t p x + showOn G t p y = 0 := by
  have h' := congrArg Score2.toScore (G.flag_interp t x y (1/2)).symm
  rw [h, G.flag_zero, Score2.interp_eq _ _ (by norm_num) (by norm_num),
    show (1:ℝ)-1/2 = 1/2 by norm_num] at h'
  change (panel G t x).scale (1/2) + (panel G t y).scale (1/2) = 0 at h'
  rw [← Score.add_scale] at h'
  have h'' := congrArg (·.scale 2) h'
  rw [Score.scale_scale _ (by norm_num) (by norm_num),
      show (2:ℝ)*(1/2) = 1 by norm_num, Score.scale_one, Score.zero_scale] at h''
  rw [showOn, showOn, IsoA.score, IsoA.score, ← RankHom.mapScore_add, h'',
    RankHom.mapScore_zero]

variable [G.Sound]

lemma shows_free {x} (h : N.height x = 0) : Free X.b (showOn G t p x) := by
  by_cases hx : x = 0
  · rw [hx, shows_zero]
    exact BS.free_zero (A := X)
  intro v
  have hl := GLift.Sound.level (G := G) t x hx v
  rw [h, mul_zero, mul_zero, show ∀ a : EReal, -a = 0 ↔ a = 0 from fun a => by
    constructor
    · intro ha; rw [← neg_neg a, ha, neg_zero]
    · rintro rfl; exact neg_zero] at hl
  exact (p.into.symm.fits.hom.d_retract p.into.symm.fits.inv
    p.into.symm.iso.hom_inv ((panel G t x).ge v)).trans hl

lemma shows_diff (x y) : (showOn G t p x).diffLaw (showOn G t p y) =
    gaussianReal 0 ((showOn G t p x).d2 (showOn G t p y) ^ 2).toNNReal := by
  rw [shows_d2_sq, showOn, showOn, IsoA.score, IsoA.score, Score.diffLaw,
      RankHom.pairLaw_mapScore]
  rw [show p.into.symm.iso.rankHom.scale = 1 by rfl]
  rw [ENNReal.ofReal_one, one_smul]
  change (panel G t x).diffLaw (panel G t y) = _
  unfold panel GLift.flag
  rw [Row.diffLaw_toScore_of_dim_one _ (G.dim t _), GLift.Sound.genLaw, dist_comm]

lemma shows_mist (x) : Mist (showOn G t p x) := by
  have := shows_diff G t p x 0
  rw [shows_zero, Score.diffLaw_zero] at this
  exact this
end Font
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
