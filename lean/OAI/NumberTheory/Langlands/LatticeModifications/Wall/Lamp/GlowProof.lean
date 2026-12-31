module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Shine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Hand

/-!
# Closing the scan block from Siren and marker API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Space Eon.Valid

theorem glowAPI (R : Roster) [ReelBase R] [Subsingleton R.I] [R.Valid]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
    [∀ S : Shape R, S.SirenLaw] [∀ S : Shape R, S.EchoLaw] [∀ S : Shape R, S.RoadAPI] :
    GlowAPI R where
  shines _ _ _ _ _ hx := shines_light hx
  named _ _ B z := lamp_named_surj B z
  band h i _ _ := cap_iff (ReelBase.branch h i).finiteMap
  blank _ _ _ _ _ _ hx hy := light_blank hx hy
  echo hu := hu.reads
  transfer := by
    intro S T D a b q r h h' i α β _ _ x y j c m K _ _ _ _ d B B' p hx hy read link base sec
    have hA : IsField (CommAlgCat.of R.k K) := Field.toIsField K
    refine hand_ext (ReelBase.branch h i).finiteMap
      (base.symm.trans ((h.light i x).base B.inspector d).symm)
      ((link.marks read sec ((shines_light hy).marks hA (lamp_named_surj B'))).iff
        ((shines_light hx).marks hA (lamp_named_surj B)))
  down h h' e i α _ := by
    intro _ _ hA p B _
    exact link_down h h' e i hA p B

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
