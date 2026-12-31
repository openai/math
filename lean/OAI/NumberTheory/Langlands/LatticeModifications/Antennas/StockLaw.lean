module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HomeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.RailProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.BeamProof
public import OAI.NumberTheory.Langlands.LatticeModifications.FastenLaw.Fasten

/-! # Home and beam provision -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Emission Cache Supply

abbrev Rings :=
  ∀ [Serre.Available.{0}] (K : Ac.{0}) [Tensor K], Bell K .direct

theorem homeLaw [FastenLaw] [DayLaw] [SealLaw] [Lab.BookLaw] (z : Rings) :
    HomeLaw where
  air {K _ _ _ _ _ _ x y U V _ k _ _ _ F m n _} h := by
    let e := (z K).emits h
    let α := (bareDepot K .direct).emit k F m n
    exact Crosses.home (W := Blade.wing e.admits)
      ⟨FastenLaw.core h.src h.ignited.wide .direct,
        ⟨Blade.carried (eff := F.plainHead.eff)
          (X := (seedsGen (bill x U F m) F.cone).post α.h)
          (Y := seedsGen (bill y V F n) F.cone) e.admits e.carries.some (0 : Idle)⟩,
        fun _ => rfl⟩
  incl h v :=
    ⟨(h.admission .direct).includes.graph.obj v,rfl,⟨Graph.Rep.isoAt (rail_iso h).some v⟩⟩
  back {K _ _ _ _ x U _ _ _ _ F m n _ β} h a b j cf r v := by
    obtain ⟨w,p,i⟩ := fixture_width (FastenLaw.overlay a b j cf
      (h.admission .direct).includes .direct) v
    exact ⟨w,p,⟨β.h.mapIso (i.some ≪≫ Graph.Rep.isoAt (rail_iso h).some.symm w) ≪≫
      r.some.app ((pos x U F m).obj w)⟩⟩

theorem beamLaw [FastenLaw] [DayLaw] [Bare.Hand] [PairMintLaw] [Forge.DialLaw]
    (z : Rings) : BeamLaw where
  beam h := beam h (FastenLaw.core h.src h.ignited.wide .direct) (z _)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
