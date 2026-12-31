module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import OAI.NumberTheory.Langlands.UltraLimit

/-!
# Completed tangent cones: definitions

Model: the closure of the velocities of segments (scaled log vectors)
in a metric ultralimit of blowups of the space.
-/

@[expose] public section

noncomputable section
open Filter Topology NNReal Set

namespace OAI.NumberTheory.Langlands
variable {X : Type*} [MetricSpace X]

namespace CATangent

/-- A fixed choice of ultrafilter tending to zero from the right. -/
def filter : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))

def scale (t : ℝ) : ℝ≥0 := t⁻¹.toNNReal

/-- Ambient metric ultralimit. -/
abbrev Ambient (o : X) := UltraLimit filter scale (fun _ ↦ o)

def raw (o x : X) (a : ℝ) : Ambient o :=
  Classical.epsilon (UltraLimit.Represents fun t ↦ interp o x (a*t))

def carrier (o : X) : Set (Ambient o) :=
  closure (range (fun p : X × ℝ ↦ raw o p.1 p.2))

end CATangent

/-- Completed tangent cone of a CAT(0) space. -/
def CATangent (o : X) := ↥(CATangent.carrier o)

namespace CATangent

instance (o : X) : MetricSpace (CATangent o) :=
  inferInstanceAs (MetricSpace ↥(carrier o))

/-- Isometric inclusion in the ambient space. -/
def val {o : X} : CATangent o → Ambient o :=
  fun v => Subtype.val v

/-- Vector corresponding to a segment with a speed factor. -/
def chord (o x : X) (a : ℝ) : CATangent o :=
  ⟨raw o x a, subset_closure ⟨(x,a),rfl⟩⟩

instance (o : X) : Zero (CATangent o) := ⟨chord o o 1⟩

end CATangent

/-- Tangent vector of the segment `ox`, traversed in one unit of time. -/
def geoLog (o x : X) : CATangent o := CATangent.chord o x 1

/-- Directional differential of a function, defined via a representative path
in the ultralimit. For locally Lipschitz concave functions, this agrees with
the continuous extension of the directional derivative on chords. -/
def geoDiff (f : X → ℝ) (o : X) (v : CATangent o) : ℝ :=
  limUnder CATangent.filter fun t => (f (v.val.rep t) - f o) / t

/-- Predicate saying `v` is the gradient at `o` (ascending convention). -/
def IsGeoGradient (f : X → ℝ) (o : X) (v : CATangent o) : Prop :=
  geoDiff f o v = dist v 0 ^ 2 ∧ ∀ w, geoDiff f o w ≤ pairing v w

def geoGradient (f : X → ℝ) (o : X) : CATangent o :=
  Classical.epsilon (IsGeoGradient f o)

end OAI.NumberTheory.Langlands
