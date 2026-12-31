module
public import OAI.NumberTheory.Langlands.Aperture
public import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective
public import OAI.NumberTheory.Langlands.PriceTrim
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Wires.Free

/-! Trimming roofs into free windows. -/

public section
namespace OAI.NumberTheory.Langlands.Wires
open Depths DG
open scoped Ac

variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C] (W : Wires N C) [W.Rich]
  (w : {x : ℝ // 0 < x}) (X : N)

theorem aperture_lifts : Db.Lifts (W.aperture w X) :=
  fun _ _ hp ↦ W.panel_projective w (aid (W.panel w X)) hp

theorem aperture_self_cover (S : Sb (W.aperture w X)) :
    ∃ t : Mor (W.aperture w X) S.obj, t.Epic := by
  refine W.panel_cover (w := w) X (le_trans ?_ (W.profile_eval_le w X 0))
  have := W.depthBounded
  exact (len C).profile_monic ((Aperture.exact C w).map_monic S.incl_monic) 0


variable [QLinear C] [Db.Law]

theorem aperture_detector :
    (Db.price (Aperture C w)).ProjectiveDetector (-1/2)
      (Db.unit _ (W.aperture w X)) :=
  Db.projective (W.aperture_lifts w X)

theorem aperture_trims :
    (Db.price (Aperture C w)).Trims ((Db.up _).obj (W.aperture w X)) 2 := by
  refine Price.trims_of_self_cover (Db.unit_exact _) (Db.unit_equiv _).full
    (Db.unit_equiv _).essSurj _ (Db.up_mass _) (W.aperture_self_cover w X) ?_
  intro Z f hf
  exact ((W.aperture_detector w X).probe Z).injective (hf.trans (Cuts.Hmap_zero ..).symm)

end OAI.NumberTheory.Langlands.Wires
