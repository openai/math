module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Sling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.TurnCap

/-! # Spectator gain for banners -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


/-- Oriented multiplication, always in right-spectator convention. -/
def cross (d : Bool) (p v : Batch M.N) (i : I) :
    Mor (M.value v i ⊗ₒ M.value p i) (M.value (joint d p v) i) :=
  match d with
  | false => (tBraid _ _).hom ≫ₐ M.mult i _ _
  | true => M.mult i _ _

variable (g : Batch M.N) (a : ∀ i, M.N i)
variable {q : Batch M.N} (e : Rib q (g.mul (.pure a))) (i : I)

def hoist : IsoA (M.value g i ⊗ₒ a i) (M.value q i) :=
  (M.extend_isIso i (g i) (a i)).iso.trans (M.reel i (e.val i)).symm

theorem hoist_reel :
    (hoist g a e i).hom ≫ₐ (M.reel i (e.val i)).hom = M.extend i (g i) (a i) := by
  simp [hoist]; rfl

theorem rewinds_hoist :
    M.Rewinds i (g i) (q i) (a i) (hoist g a e i).hom := by
  apply M.rewinds_of_reel i _ (e.val i)
  rw [hoist_reel]
  exact M.rewinds_extend _ _ _

theorem gain_reel (s : Batch M.N) (v : Grain M.N) (x) :
    (gain s v a x i).hom ≫ₐ (M.reel i ((sling s v a x).val i)).hom =
      M.extend i (stack s v.box x i) (a i) := by
  apply Machine.extend_ext
  exact fun j => (turn_gain_reel _ _ _ _ _ j).trans (M.into_extend _ _ _ _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
