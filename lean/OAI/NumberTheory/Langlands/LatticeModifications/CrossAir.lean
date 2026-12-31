module

public import OAI.NumberTheory.Langlands.LatticeModifications.Upwind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac

/-! # Upwind sources -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

namespace PIT.Kite

variable {I : Type} {M : Machine I}

theorem Spans.openSky
    {K : Provider M} {s : Station I} {p : Lamps M}
    (h : Spans s p K) {a b : Stamp M} {r}
    (ha : a.Scaled s r) (hb : b.Scaled s r)
    {l : Region M} (zone : BankZone s.U l) :
    (K a b l).OpenSky s p l :=
  ⟨h.support ha hb zone,h.firm ha hb zone⟩

end PIT.Kite

-- Control projection reduction across Year, Age
set_option backward.isDefEq.lazyProjDelta false in
theorem crossAir [Bare.Hand] {f : Kite.Mill} (w : f.Wide) :
    UpwindLaw where
  winds h := by
    obtain ⟨_,a⟩ := h
    refine
      { setup := a.setup
        bank := a.exterior
        fly := fun ha hb _ z => ⟨_, (w a.aboard).openSky ha hb z⟩
        loft := ?_ }
    intro G T _ X i j r t K runs p q k
    apply a.clearView.loft _ p q k
    exact ⟨a.setup,runs,le_rfl,a.basic.heading⟩

end OAI.NumberTheory.Langlands.LatticeModifications
