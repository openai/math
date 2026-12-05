module
public import OAI.Yamabe.Fredholm.FiberTransport
public import OAI.Yamabe.Fredholm.DeterminantOrientation

namespace OAI

/-!
# Orientation convergence

For real Fredholm maps from E to F, define convergence of orientations
by adding columns at the limiting operator. This also defines parallel
transport along paths in the space of Fredholm operators.

Definitions. The interface (proofs of invariance under all choices,
continuity of operations, etc.) assumes Banach spaces.
-/

noncomputable section
@[expose] public section

namespace Yamabe.Fredholm
open _root_.ContinuousLinearMap Function unitInterval

variable {E F V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace DetOrientation

/-- Read in a chart: columns stabilize to surjective operator; rows identify kernel
with a fixed space. -/
def frameOrientation (L : E →L[ℝ] F) (c : V →L[ℝ] F) (r : (E × V) →L[ℝ] W)
    (ov : LinearOrientation V) :
    DetOrientation L →ₛ LinearOrientation W :=
  ((augment L c).flip ov).trans <| (kernelOrientation _).trans <|
    LinearOrientation.fmap (r.comp (L.coprod c).ker.subtypeL).toLinearMap

def defaultColumn (L : E →L[ℝ] F) : Σ n : ℕ, (Fin n → ℝ) →L[ℝ] F :=
  Classical.epsilon fun c => Surjective (L.coprod c.2)

def defaultRow (L : E →L[ℝ] F) : E →L[ℝ] L.ker :=
  Classical.epsilon fun r => ∀ x : L.ker, r x = x

def frameIdentification (L L' : E →L[ℝ] F) : DetOrientation L' →ₛ DetOrientation L :=
  let c := (defaultColumn L).2
  let r := defaultRow (L.coprod c)
  (frameOrientation L' c r (LinearOrientation.pos _)).trans (frameOrientation L c r (LinearOrientation.pos _)).symm

end DetOrientation

/-- The sign local system on Fredholm operators. -/
def determinantBundle : SignBundle (DetOrientation (E := E) (F := F)) where
  admissible := IsFredholm
  identify L L' := (DetOrientation.frameIdentification L L').toEquiv

/-- Convergence of determinant orientations. Requires
limiting and eventually all operators Fredholm; convergence of operators
is in norm. -/
abbrev DeterminantLimit {X : Type*} (l : Filter X) (f : X → E →L[ℝ] F)
    (s : ∀ i, DetOrientation (f i)) (L : E →L[ℝ] F) (o : DetOrientation L) : Prop :=
  determinantBundle.Converges l f s L o

namespace DetOrientation

/-- Orientation transport along a path. -/
abbrev pathTransport (f : I → E →L[ℝ] F) : DetOrientation (f 0) →ₛ DetOrientation (f 1) :=
  determinantBundle.pathTransport f

/-- Orientation transport along a straight segment. -/
abbrev segmentTransport (L L' : E →L[ℝ] F) : DetOrientation L →ₛ DetOrientation L' :=
  determinantBundle.segmentTransport L L'

end DetOrientation

end Yamabe.Fredholm

end

end

end OAI
