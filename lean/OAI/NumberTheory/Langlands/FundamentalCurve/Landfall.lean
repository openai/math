module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Canvas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Storm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Package
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.Unary
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Assembly for unary and standard torsors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Shadow Recovery Sample Sites

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
variable (T : Tower B) [T.Valid] [SecondCountableTopology T.K]



structure Recovery.Forecast : Prop where
  shadow : HaveShadow
  split : HaveSplitting
  knife : HaveKnife
  storm : HaveStorm

namespace Tower

variable (h : Forecast)
include h

variable [∀ L : T.Level, L.CoreScores]

/-- Plain (left and middle) nodes use a trivial climate group. -/
theorem simple_frost {N : Type} {D : Stage (fun _ : N => B.model)} {a : N}
    (f : Frost (W := T.high.wires) D a T.high.frame T.high.score)
    (m : D.MatrixRoom) : SimpleSite D.stack := by
  have := h.shadow
  have := T.high.score.nontrivial
  obtain ⟨_,_,_,ω,r⟩ := h.storm T.high (1 : Unit →ₜ* T.K) (by
    ext
    constructor
    · rintro ⟨_,rfl⟩; exact Subgroup.one_mem _
    · intro v; exact ⟨(),(Subgroup.mem_bot.mp v).symm⟩)
  have : Scores.Play (W := T.high.wires.Live) B.model T.high.score := Level.CoreScores.play (L := T.high)
  have e := h.knife ω f T.high.frame_good T.high.stable T.high.kerSplit r.trim r.rooted
  exact (h.split _ (D.closedTheorem m).canClose e).simple (originBridge D)

section
variable [T.high.Table]

open Context

theorem simple_left :
    SimpleSite (T.high.game.stage (free _ 1)).stack := by
  have := h.shadow
  have : Scores.Play (W := T.high.wires.Live) T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
  have u := T.high.operators.single_stage
  have mg := T.high.merges _ (T.high.amplifies (free _ 1))
  refine T.simple_frost h
    ⟨⟨_,u.pure T.high.frame_good⟩,u.rat,u.injective,⟨?_,?_⟩⟩
    ((T.high.hasClear (by exact Nat.zero_lt_one)).matrixRoom
      T.high.frame_good.toSound mg)

  · intro I J l r d
    obtain ⟨p,i,c,z⟩ := mg.pack I J l r d
    exact ⟨p,i,c.clean _,z⟩
  · intro A I J l r d
    obtain ⟨p,i,c,z⟩ := mg.return_ A I J l r d
    exact ⟨p,i,c.clean _,z⟩

end

open Standard

variable [∀ L : T.Level, L.CompactLaws]

theorem simple_mid (S : Cof) : SimpleSite (T.mid.stage S.val).stack := by
  have := h.shadow
  exact T.simple_frost h ⟨⟨_,T.mid_pure _⟩,fun x => (T.mid.ok _ x).rat,T.mid.injective _,
    T.mid_merges _⟩ (T.mid_matrix _)


variable [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem simple_bare (i : Standard.Shape) (o : i.ok .left) :
    SimpleSite (T.canvas.stage i).stack := by
  cases i with
  | left => exact T.simple_left h
  | mid S => exact T.simple_mid h S
  | right => exact False.elim o

theorem universal_right (b : T.canvas.Baton) (S : Cof) :
    Universal (Canvas.Clear.rightLaw b S) := by
  have := h.shadow
  let a : Kept (Evaluations B) S.val := ⟨⟨.gen,0⟩,trivial⟩
  let f : Frost (W := T.low.wires) (T.right.stage S.val) a T.low.frame T.low.score :=
    ⟨⟨_,T.right_pure _⟩,fun x => (T.right.ok _ x).rat,T.right.injective _,T.right_merges _⟩
  obtain ⟨_,_,_,ω,r⟩ := h.storm T.low (.id T.K) (by
    ext
    constructor
    · intro; trivial
    · exact fun _ => ⟨_,rfl⟩)
  let c : T.canvas.RightClimate S := ω.climate f
  have : Scores.Play (W := T.low.wires.Live) B.model T.low.score :=
    Level.CoreScores.play (L := T.low)
  have q := h.knife ω f T.low.frame_good T.low.stable T.low.kerSplit r.trim r.rooted
  have := T.low.score.nontrivial
  have s := h.split _ ((T.right.stage _).closedTheorem (T.right_matrix _)).canClose q
  refine Canvas.Clear.universal (c := c) ⟨?_,?_,?_⟩ b s
  · exact r.cold
  · exact r.turn
  · rintro g ⟨p,i,v,w,t⟩ x y d a b ha hb ma mb na nb u z e

    exact r.shared g v t d ha hb (ma.map c.vault.subtype) (mb.map c.vault.subtype)
      (fun h => na (Subtype.ext h)) (fun h => nb (Subtype.ext h)) _
      ((T.canvas.includes.ok (T.right.ok _ u)).strictAt i w)
      (congrArg Subtype.val z) (congrArg Subtype.val e)

theorem universal_canvas (b : T.canvas.Baton) : b.phases.card.label.Universal :=
  b.universal (T.simple_bare h) (T.universal_right h b)

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
