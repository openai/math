module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Horizontal lips. Index: generic kernel cut after realization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open CategoryTheory.Langlands

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

@[expose] public section

abbrev _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Funnel (L : T.Level) :=
  Lip (L.horiz false).F

abbrev wet (A : L.Funnel X) : Lip B.R.nInclT X :=
  A.send (L.horiz false).realize.toBasedTMap

def index (A : L.Funnel X) : (B.R.ofN X).Cut :=
  L.liftCut A.teeth

lemma teeth_wet (A : L.Funnel X) : A.wet.teeth = A.index :=
  teeth_send ..

abbrev turn (A : L.Funnel X) (z : L.Z) : L.Funnel X :=
  A.send (L.D.translate false z)

lemma index_turn [ResolutionAPI false] (h : L.LiftAction) (A : L.Funnel X) (z : L.Z) :
    (A.turn z).index = L.D.eval (X := X) z A.index := by
  unfold turn index
  rw [teeth_send]
  exact h.liftCut _ _ _

lemma index_incl [ResolutionAPI false] {M : T.Level}
    {m : BasedMap (L.horiz false).F (M.horiz false).F}
    (h : L.D.sub.IsInclusion M.D.sub m)
    (A : L.Funnel X) : (A.send m.toBasedTMap).index = A.index := by
  unfold index
  rw [teeth_send]
  exact liftCut_inclusion _ _ h _

end

lemma teeth_pad (A : Lip B.R.nInclT X) (Z) :
    (A.pad Z).teeth = A.teeth.tensor (⊤ : (B.R.ofN Z).Cut) := by
  have e : (A.pad Z).arrow = A.arrow ▷ₐ B.R.nIncl Z := Mor.aid_seq _
  have g : (A.pad Z).ga = A.ga ▷ₐ (B.R.ofN Z).gen := by
    unfold ga; rw [e]
    refine (Bundle.map_tensor _ _ _ _ A.arrow (aid (B.R.ofN Z).obj)).trans ?_
    erw [Bundle.map_aid]
    rfl
  unfold teeth; rw [g,Sb.tensor_top]
  exact (tRight_exact (B.R.ofN Z).gen |>.sub_ker _).symm

public lemma index_pad (A : L.Funnel X) (Z) :
    (A.pad Z).index = A.index.tensor (⊤ : (B.R.ofN Z).Cut) := by
  rw [← teeth_wet, ← teeth_wet]
  exact (A.pad_send _ Z).teeth.symm.trans (teeth_pad ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
