module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed

/-!
# Admissions for show booths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Theme.Show

open _root_.CategoryTheory DG Supply

variable {I : Type} {S : Theme I} {U : UFrame I} (x : S.Show U)
variable (c : Seal.Mode)

/-- Validity properties used for formal composition. -/
structure Lights (F) (m : S.Records) : Prop where
  ready : (x.scene F m).Ready
  staffed : (x.venue c F m).Staffed
  cast_pre ⦃D j E k⦄ (u : x.Includes D j E k) (v : x.Includes E k F m) :
    Nonempty ((x.cast c E k F m).pre (u.seeds D.plainHead.eff) ≅ x.cast c D j F m)

/-- A horizontal sale. -/
structure Sale (F) (m : S.Records) (G) (n : S.Records) (r : ℝ) : Prop where
  source : x.Lights c F m
  target : x.Lights c G n
  includes : x.Includes F m G n
  soldAt : (x.scene F m).SoldAt c (x.venue c G n) (F.route G) (x.cast c F m G n) r

/-- Admitted entry point. -/
def Admits (F : Face) (G : Face) (n : S.Records) :=
  (x.venue c G n).P.Admits F.cone (F.route G)

structure Admission (F) (m : S.Records) (G) (n : S.Records) (r : ℝ) : Prop
    extends x.Sale c F m G n r where
  admits : x.Admits c F G n

end Theme.Show

end OAI.NumberTheory.Langlands.LatticeModifications
