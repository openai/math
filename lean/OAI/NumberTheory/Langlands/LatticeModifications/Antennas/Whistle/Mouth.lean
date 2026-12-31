module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch.ClearTack
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float

/-! # A clear stamp-switch on its suitable vertices -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (a : Dial x U F m d s) (r : Stamp (x.machine m))
variable {p : x.Buttons} {t : ℕ → ℕ}

namespace Whistle

variable (x U F m)

abbrev ready (v : (net x U F m).Obj) :=
  r.Fits (m.station U F) v.val.box

abbrev part : Graph :=
  ⟨{v // ready x U F m r v}, fun v w => (net x U F m).edge v.val w.val⟩

abbrev span : (part x U F m r).Map (net x U F m) :=
  ⟨Subtype.val,fun e => e⟩

variable {x U F m}

abbrev drill : Punch (bill x U F m) (part x U F m r) (Line ℚ d) :=
  ⟨(span x U F m r).comp (row x U F m),a.ruler⟩

abbrev Seated := (drill a r).placed r 1

lemma seated {G} {f : Graph.Map G (bill x U F m).seeds}
    (h : (Abacus.mk r a.ruler).Placed (bill x U F m) 1 f) :
    Seated a r :=
  ⟨h.pos,h.scaled,h.packet,fun v => v.property⟩

variable {a r} (k : Whistle x U F m r)

abbrev Blow (k : Whistle x U F m r) (a : Dial x U F m d s) :=
  (drill a r).Loft (x.viewer m) k

lemma blow [Bare.Hand] {b}
    (g : x.Age U p t b F m)
    (hk : k.ok) (hs : Seated a r) : k.Blow a := by
  have c := g.clearView
  have glass : (x.viewer m).ClearGlass := ⟨c.dark,c.factor⟩
  have T : (drill a r).Taut :=
    ⟨g.setup,a.calibrated.toRuns,le_rfl,g.basic.heading⟩
  have hp : (drill a r).placed (bill x U F m).stamp 1 :=
    (g.atMark.placed g a.calibrated.accepts).pre (drill a r).seeds
  refine ⟨T.tacks hp hs hk,T.setup,T.ruler,glass,?_⟩
  intro z hz
  exact (glass.path.finite_obj_iff ..).mpr (c.capped _ (T.good hp hz))

end Whistle

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
