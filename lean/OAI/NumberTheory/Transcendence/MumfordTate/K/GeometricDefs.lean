module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.StructureDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups.RSys

/-- Comparison inputs. -/
class GeometricTheory : Prop where
  category : HGeometric.HCategory

/-- Paper 1:

* `thm:K-intersection` (archimedean),
* `thm:K`,
* `cor:K-levels`.

Also the graded-piece characterization of the unipotent radical and
corroboration of interpretation via systems.
-/
structure StructureTheorem : Prop extends Pred.KStructure HGeometric

end OAI.NumberTheory.Transcendence.MumfordTate.K
