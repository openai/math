module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-! # Domestic edges depend only on viewer germs -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG PIT

attribute [local instance] haveCanvasLaw haveCastLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (m : Seal.Mode)

/-- Extract shoot of an edge, including the identity shoot on
the purely formal verticals. -/
abbrev shot {i j} (e : P.bill.seeds.edge i j) : P.Shot i.1 j.1 :=
  P.bill.grove.shoot _ e

structure Punched : Prop where
  same {i j} (e f : P.bill.seeds.edge i j) :
    P.Same (P.shot e) (P.shot f) → (P.A.gen m).map e = (P.A.gen m).map f
  unit {i} (e : P.bill.seeds.edge i i) :
    P.shot e = Shoot.id _ _ → (P.A.gen m).map e = 𝟙 _

theorem punched {b} (h : P.bill.Production P.F.cone b) :
    P.Punched m := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,d⟩ e f s
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : d = 0 := Subsingleton.elim _ _
    refine h.map_eq m e f (fun t _ _ => ?_)
    have : P.paint (P.shot e) t = P.paint (P.shot f) t := agree s t
    exact this
  · intro i e v
    let t := h.tender m
    apply t.eq (t.stroke e) t.id
    unfold shot at v
    rw [v]
    exact .of_forall (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
