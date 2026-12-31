module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Crew

/-!
# Local criterion at a gap

To prove high-degree vanishing into the cone of a relief: cover the omitted-edge
complement using a fresh advance whose late gaps are clear in a crew of
readers, for starting labels near the desired gap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I}

variable [AddCommGroup D]

namespace Launch
variable (l : Launch M D)

/-- Board with a relief direction added. -/
@[instance_reducible]
def band (d : D) : Board M D (l.n+1) where
  obj v := (l.obj (Fin.tail v)).tilt (if v 0 then -d else 0)
  map := fun {v w} h => l.board.map (show Fin.tail v ≤ Fin.tail w from fun _ => h _)

end Launch

/-- Late layers for an offset context; whenever away vertices live,
the reader sees no late gaps. -/
def Reader.Late (r : Reader M D) (e : Edict M D ι) (d : D) (z : ι → ℚ)
    (l : Launch M D) :=
  ∀ x : Context M D, x.OK e.st → x.Use e.st l.all →
    e.head.lab x.pre.tag = z →
    let B := (l.band d).wl x.sheet
    (∀ v, Band.Away v → e.head.Live (B.obj v).tag) →
      ∀ k, 3 ≤ k → r.Clear B k

/-- Criterion at label gap `z`. -/
def Crew.Cure (a : Crew M D) (e : Edict M D ι) (d : D) (z : ι → ℚ) :=
  e.head.eff d ∧ e.Rise (fun l =>
    ∀ᶠ y in 𝓝 z, ∀ r, a r → Reader.Late r e d y l)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
