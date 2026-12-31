module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.RoadLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.BeamLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TurnLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.SaddleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SquareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hem

/-! # RoadLaw assembly -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Lab

section

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m n : S.Records}

lemma board_iso [BareLaw] {p s} (a : x.Incl U p s F m n 1)
    (r : Reversible x U p s F m n) :
    IsIso ((bareDepot K .direct).incl U x F m n) :=
  let ⟨_,_,f,g,j,k⟩ := r
  (bareLaw K .direct).base.incl_iso a f g j k

end

theorem roadLaw [BareLaw] [RailLaw] [BeamLaw] [SaddleLaw]
    [EnlargeLaw] [EnlargeSquareLaw] [DayLaw] [BookLaw] [SealLaw] :
    RoadLaw where
  board H _ b := by
    have v := H.valid.layout
    have e := incl_resize v.xok b.X
    have f := incl_resize v.yok b.Y
    have g := incl_resize v.zok b.X
    have a := (SaddleLaw.plus_enlarges H.valid).toGrowth
    exact
      ⟨(RailLaw.railway e).leg.linked.reach,
       (RailLaw.railway f).leg.linked.reach,
       (RailLaw.railway g).leg.linked.reach,
       ⟨(a.incl e g .direct).symm⟩,
       fun h => ⟨board_iso e (rev_resize v.xok h.X),
         board_iso f (rev_resize v.yok h.Y),
         board_iso g (rev_resize v.zok h.X)⟩⟩
  fly H H' f :=
    ⟨(BeamLaw.beam f.X).leg.reach, (BeamLaw.beam f.Y).leg.reach,
     (BeamLaw.beam f.Z).leg.reach,
     EnlargeSquareLaw.emit (SaddleLaw.plus_enlarges H.valid).toGrowth
       (SaddleLaw.plus_enlarges H'.valid).toGrowth _ f.X f.Z .direct,
     False.elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
