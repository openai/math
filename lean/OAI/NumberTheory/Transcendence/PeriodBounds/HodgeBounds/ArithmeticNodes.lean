module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RouteSelection

/-!
# Arithmetic nodes

Node assignment in the coordinate relative to center as always.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set

variable [Digit] {V : Chapel} {I : Type} {i : I}

namespace RouteSelection
variable (g : RouteSelection V)

abbrev len (j : V.J) (k : (V.f j).I) := (g.L.stem j k).n
abbrev Node (j : V.J) (k : (V.f j).I) := Fin (g.len j k + 1)

/-- Arithmetic node. none for start. -/
def node (j : V.J) (k : (V.f j).I) (b : g.Node j k) : Option V.A :=
  Stop.read
    (fun z => some (TiltedLaw.set g.key.val (g.L.keys z) - g.O.center j))
    none (some (V.f j).C.aux)
    ((g.L.stem j k).stop b)

def vertices (j : V.J) : Finset V.A := by
  classical
  exact ((finite_range (fun x : Σ k, g.Node j k => g.node j x.1 x.2)).preimage
    (Option.some_injective _).injOn).toFinset

end RouteSelection

namespace Hour

/-- Motion-compatible comparison including the center coordinate chosen for paths. -/
structure Holds (a : Hour V I) (p : a.Choice i) (loc : V.T → V.A →+* ℂ)
    (D : Set V.T) (d : ℝ) (O : Origin V) : Prop extends a.Track p loc D d where
  center (s : ℂ) (hs : ‖s‖ < d) (j : V.J) :
    loc (a.place p s) (O.center j) = O.loc j (a.place p s)

/-- Stage and center. -/
structure Anchored (a : Hour V I) (m : Stage V) (O : Origin V) : Prop
    extends a.AdmissibleStage m where
  holds {i : I} (p : a.Choice i) : ∃ loc D, a.Holds p loc D m.size O

/-- Archimedean node. -/
def node (a : Hour V I) (p : a.Choice i) (g : RouteSelection V) (s w : ℂ)
    (j : V.J) (k : (V.f j).I) (b : g.Node j k) : ℂ :=
  g.L.node j (a.place p s) (p.σ (a.b g.key)) k b (a.arg p j w)

/-- Short-path mark at c. -/
def star (a : Hour V I) (p : a.Choice i) (g : RouteSelection V) (s : ℂ) (j : V.J) :=
  g.mark j (a.scene p g.key g.c s)

end Hour

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
