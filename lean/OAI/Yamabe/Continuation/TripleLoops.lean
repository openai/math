module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.Continuation.ConstrainedMaps
public import OAI.Yamabe.Continuation.PolynomialClasses
import OAI.Yamabe.Continuation.GroupPeriodicity
import OAI.Yamabe.Continuation.PathFibration
import OAI.Yamabe.Continuation.LocalContractibility
import OAI.Yamabe.Continuation.HomotopyInvariance
import OAI.Yamabe.Continuation.SphereConnectivity
import OAI.Yamabe.Continuation.LoopCohomology
import OAI.Yamabe.Continuation.LoopVanishing

namespace OAI

/-!
# Rational acyclicity of the third iterated loop space
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace

namespace Hirsch

def onComponent {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) :
    pathComponent x ≃ₜ pathComponent y :=
  e.subtype (by
    subst y
    intro z
    change Joined x z ↔ Joined (e x) (e z)
    constructor
    · rintro ⟨p⟩
      exact ⟨p.map e.continuous⟩
    · rintro ⟨p⟩
      have : Joined (e.symm (e x)) (e.symm (e z)) := ⟨p.map e.symm.continuous⟩
      simpa using this)

variable {X : Type} [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    [StronglyLocallyContractibleSpace X] [PathConnectedSpace X]

theorem split_tip : HasLocalSections (BasedPath.endpoint (G := X)) :=
  fun _ => BasedPath.exists_local_section _ (PathConnectedSpace.joined ..)

variable [MetrizableSpace X]

theorem poly_loops [PathConnectedSpace (Loop X)] (hx : PolynomialGenerator X) :
    VanishesAbove (Loop X) 1 := by
  let e := (Loop.equivKer (G := X)).toHomeomorph
  let := e.surjective.pathConnectedSpace e.continuous
  exact (poly_ker BasedPath.endpoint split_tip hx).homeo e

theorem acyclic_loops (hx : VanishesAbove X 1) :
    Acyclic (pathComponent (1 : Loop X)) := by
  let e := (Loop.equivKer (G := X)).toHomeomorph
  have hc := acyclic_ker₀ BasedPath.endpoint split_tip
    e.symm.isOpenEmbedding.locallyPathConnectedSpace
    (fun n hn => hx n (by omega))
  exact Acyclic.of_homotopyEquiv
    (onComponent e 1 1 (map_one Loop.equivKer)).toHomotopyEquiv hc

end Hirsch

/-- The identity path component of the third loop group of a topological
group homeomorphic to S³ is rationally acyclic. -/
public theorem acyclic_loop3 (G : Type) [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (h : Nonempty (G ≃ₜ sphereEucl 3)) :
    Acyclic (pathComponent (1 : Loop (Loop (Loop G)))) := by
  let := slc_sphere h
  let := (Classical.choice h).isEmbedding.metrizableSpace
  let := loop_pathconn G h
  let := loop2_pathconn G h
  exact Hirsch.acyclic_loops (Hirsch.poly_loops (poly_loop G h))

end Yamabe.Continuation.RationalCohomology

end

end OAI
