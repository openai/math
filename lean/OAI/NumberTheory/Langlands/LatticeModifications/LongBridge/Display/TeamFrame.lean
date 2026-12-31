module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Display.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Team
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Redirect
public import OAI.NumberTheory.Langlands.Sq.SqProdPi

/-! Stacking displays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable [Abel D]

namespace Display

variable {I : Type} [Finite I]
variable {F : AF C D} {X : I → Track E D}
variable (p : ∀ i, Display F (X i))

def stack : Display F (team X) where
  ratio := team (fun i => (p i).ratio)
  q v := redirect (Sq.prodPi fun i => (p i).q v) (F.biproIso _)
  natural e := by
    dsimp only [team]
    refine redirect_square _ _ _ _ ?_ (F.biproIso_natural _)
    intro x y h
    rw [Sq.prodPi_has] at h ⊢
    intro i
    simpa [team] using (p i).natural e (h i)

lemma stack_hi (v) :
    (stack p).hi v = Sb.prodPi fun i => (p i).hi v := by
  exact (redirect_hi _ _).trans (Sq.prodPi_hi _)

lemma stack_lo (v) :
    (stack p).lo v = Sb.prodPi fun i => (p i).lo v := by
  exact (redirect_lo _ _).trans (Sq.prodPi_lo _)

end Display
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
