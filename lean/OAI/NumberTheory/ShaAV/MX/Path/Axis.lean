module

public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Smooth.Arc

/-!
# Coordinate axis arcs

The probes that go into formal tests of the ordinary transfer use the
individual coordinate axes of the chosen chart.
-/

@[expose] public section
noncomputable section

namespace SAV.AV.Params

variable {X : AV} (p : X.Params)

/-- Restrict the formal chart to a single variable. -/
def axis (i : Fin X.g) : X.Arc Unit :=
  (p.arc 0).subst fun j => if j = i then MvPowerSeries.X () else 0

@[simp] lemma axis_base (i : Fin X.g) : (p.axis i).base = 0 := by
  simp [axis]

end SAV.AV.Params
