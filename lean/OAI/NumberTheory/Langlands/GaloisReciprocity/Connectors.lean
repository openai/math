module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Strong
import OAI.NumberTheory.Langlands.SplitPlaces
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.FRep.ScalarSimple

/-! Descent proof connectors. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

theorem tensorSS : TensorSS where
  tensor h := h.tensor

theorem artGeo [PeriodRings] [GeoAPI] : ArtGeo where
  geometric h := h.geometric

theorem splitLoc : SplitLoc where
  degree {F} _ _ f b v w h := by
    have : w.val.p = v.p := by rw [← w.val.p_restrict f, w.property]
    have hs : ImagSplit F w.val.p.val := by simpa only [this] using h
    let := (b.finite v w).base.toAlgebra
    change Module.finrank v.Comp w.val.Comp = 1
    apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    exact hs.bijective_comp _ ((b.finite v w).base.isometry_of_continuous_local (b.cont_fin v w))

theorem artSep : ArtSep where
  separates {_} _ _ {_} _ ι {x y} h := by
    obtain ⟨X, hX⟩ := not_forall.mp (mt (isConj_of_char_eq x y) h)
    refine ⟨X.urep.rep.map ι.symm.toRingHom,
      X.urep.isContinuous_rep.openKer.map _, X.simple.semisimple.map _, ?_⟩
    rw [FRep.char_map, FRep.char_map, X.urep.char_rep]
    exact ι.symm.injective.ne hX

end OAI.NumberTheory.Langlands.GaloisReciprocity
