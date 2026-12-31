module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw.Overtone
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Picnic

/-! # Compare factors by realized-script uniqueness -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

private lemma close {X Y : DGCat.{0}} [Stable X] [Stable Y]
    {P : Price X.triCat} {Q : Price Y.triCat} {f g : Enh X Y} {r : ℝ}
    (e : f ≅ g) (h : P.Factor Q g.ob r) :
    P.Factor Q f.ob r where
  nonneg := h.nonneg
  charge x := (Q.Z_iso (isoV e x)).trans (h.charge _)
  mass x := (Q.mass_iso (isoV e x)).trans (h.mass _)
  high hx := Q.high_iso (h.high hx) (isoV e _).symm
  low hx := Q.low_iso (h.low hx) (isoV e _).symm

variable [BellLaw] [Years.SummerLaw] [RoofLaw] [Shuttle.TicketLaw]

theorem overtone : OvertoneLaw where
  ring := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ q val V hot
    have k := festive val
    obtain ⟨g, r, ⟨e⟩, conv, est⟩ := BellLaw.tolls val V hot
    refine ⟨r,conv,fun {_} hb z hz => ?_⟩
    obtain ⟨i⟩ := hb.T q hot
    have dc := k.X.dc hz
    obtain ⟨j, _⟩ := (k.encore hz h.X).lift_iso
      ((hb.boundedT hz hz q hot).1.realizes_pres dc dc)
      ((est z hz).2.realizes_pres dc dc)
      (Row.srcIso i ≪≫ e.symm)
    exact close j (est z hz).1

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
