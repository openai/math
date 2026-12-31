module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcAPI
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.LMS.Stage.StageReceipt
import OAI.NumberTheory.Langlands.EN.LiftGeo.Tight
import OAI.NumberTheory.Langlands.LMS.Stage.Ruler.RulerCost
import OAI.NumberTheory.Langlands.Search.Postage.LocalPostage
import OAI.NumberTheory.Langlands.Search.PairHeadClosure
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeGaussian
import OAI.NumberTheory.Langlands.LMS.CenterClosure

/-!
# Posting loom rows via rulers
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom

open Combinatorics.Langlands

open Arrows EN LMS Search

attribute [local instance] centerAPI pairHead

variable {V : Type} {n : V → ℝ}

section Lift
variable [JTheory.{0}] [HaveHeight.{0,0}]
variable {K : LabelKit} {W : World K V} {C : Ac.{0}} [Tensor C] [Rows C]
  {F : SGFun K.groupoid (Row.core C)} {S T : Stage C n}
  (L : Lift W S F) (B : ALab K) {k} (r : S.Ruler k T)

omit [JTheory] [HaveHeight] in
theorem tight_closed (v) (x) (hx : x ∈ Em.closedEm (W.loc v) B) :
    (L.loc v).Tight x := by
  have c : IsClosed {x : State (W.loc v) B.lab | (L.loc v).Tight x} :=
    (isClosed_eq (((L.loc v).continuous B.lab).dist continuous_const)
      (continuous_id.dist continuous_const))
  refine closure_minimal ?_ c hx
  rintro _ ⟨e,rfl⟩
  exact (L.loc v).tight_of_capped B e.capped

theorem postage (h : L.Mixes) :
    Postage W B T.postSetup (F.row B.lab) (k ^ 2)
      (fun q x => r.site q ((L.geo q).map x)) where
  wt := L.wt.symm
  zero := by rw [LiftGeo.map_zero]; exact r.gen.map_center _
  solar v x := by
    change r.loc v ((L.geo _).map (W.sunAt (.loc v) x)) = _
    rw [L.map_sunAt, S.sun_loc, r.solar]
  height x := by
    change T.ht.h (r.gen _) = _
    rw [r.h_gen, L.height]
  optimizer hs z := by
    rw [L.map_minimizer _ hs]
    exact r.gen_minimizer (L.wt ▸ hs) _
  mix i := by
    obtain ⟨m⟩ := h B.lab i
    refine ⟨fun x => r.gen (m.mix x), ?_, ?_, fun x => r.gen.gaussian_apply _ (m.gaussian x)⟩
    · exact fun x => congrArg (fun y => r.gen y) (m.diagonal x)
    · intro x y
      rw [r.gen.dist_eq, mul_pow, m.dist_mix_sq, Nat.cast_pow, Nat.cast_ofNat]
  closed_dist v _ _ hx hy := by
    rw [(r.site _).dist_eq, mul_pow, LiftGeo.dist_map_of_tight _
      (tight_closed L B v _ hx) (tight_closed L B v _ hy)]

end Lift

public theorem calc_of [JTheory.{0}] [HaveHeight.{0,0}]
    [FlagLayerTheorem.{0}] [AtlasPrismTheorem] [EmJointTheorem] : Calc where
  post {V n} _ _ _ _ L p X {Λ S} r hΛ hX := by
    have hdegree : L.ar.degree X = (L.world.flagDegree L.indicators X).degree :=
      L.world.degree_eq (hp := L.n_pos) (w := L.windows)
    have hm : den (Sb (L.indicators.gen X)) = len L.ar.G (L.ar.gen X) := Sb.rk_top _
    have hm' := hm.symm ▸ hX
    have ht : L.postScale X Λ ^ 2 = (den (Sb (L.indicators.gen X)) * Λ ^ 2)⁻¹ := by
      rw [hm, postScale, inv_pow, mul_pow, Real.sq_sqrt hX.le]
    have pay := postage p.L (plan.label X) r p.mixes
    let A := L.dest p X
    have hd : A.dim = 1 := p.L.gen.dim _
    let T := S.table A.grade
    let b := S.link A.grade
    let g := T.gen.indicators
    let w v := (T.loc v).windows
    let j := A.blockFrame rfl
    have receipt := b.receipt g w j hd
    unfold Posted
    rw [hdegree]
    refine ⟨_, pay.basic L.indicators receipt hΛ hm' ht, ?_⟩
    intro v Q Q'
    exact pay.plus (w := L.windows) (hp := L.n_pos) (i := L.indicators) receipt Q
      (b.windowReceipt g w j Q' hd) hΛ hm' ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
