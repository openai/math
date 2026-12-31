module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lifts
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.ElevatorGeometry.Geometry
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.CraftClosed
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Magnet
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Return
import OAI.NumberTheory.Langlands.FrobeniusLabel
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI.KilnFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker.MatchmakerFinal

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands FundamentalCurve

open scoped Period.Canonical
open ArithmeticIntersections Arith GaloisReciprocity Interp

theorem final : Lifts ElevatorGeometry := by
  have := HaveTiltTrick.proved
  have := ZpMatRep.redBounds
  have := haveScene
  have := Base.haveDual
  have := HaveTower.proved
  have := haveSC
  have := KilnAPI.proved
  have := Stem.Matchmaker.proved
  apply lifts_of_supply ElevatorGeometry returnLaw
  refine supply ?_ ?_ craft
  · intro B _
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  -- As in Interp.Arsenal, labels
  intro H p hu
  have h : LField.of (ClosureHom.id ℚ) ≤ H.toLField := by
    unfold LField.of
    refine LField.ofEmb_le (algebraMap ℚ H) fun x => ?_
    exact RingHom.congr_fun (show H.toLField.emb.comp _ = _ from Subsingleton.elim _ _) x
  obtain ⟨w, hw, e⟩ := (FinPlace.frobenius_label_iff h (FinPlace.ratEquiv.symm p)
    (by simpa using hu) (H.proj (fr p))).mpr ⟨1, by simp [fr, FinPlace.aFrob]⟩
  exact ⟨w, by simpa only [FinPlace.p_restrict, FinPlace.p_ratEquiv_symm]
      using congrArg FinPlace.p hw, by simpa using e⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
