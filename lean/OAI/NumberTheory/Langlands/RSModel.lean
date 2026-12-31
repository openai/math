module

public import OAI.NumberTheory.Langlands.RS.Fiber.WhFiber
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.HilbRep.Sm

/-!
# Fiber models

For a finite place, use the smooth module itself, with discrete topology.
For an infinite place, use the smooth vectors, testing functional equations on
K-finite vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open RS

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Smooth representation as a fiber; discrete topology.

Not reducible; in bundled expressions taking the topology into account, write the
carrier as `π.fiber.V` to keep the discrete topology (rather than any other topology
on the underlying space). -/
def SmRep.fiber (π : SmRep G) : Fiber G where
  V := π
  top := ⊥
  act := π.ρ
  test := fun _ => True

/-- Discrete topology in the smooth representation fiber.
Use `letI` locally to activate as needed. -/
theorem SmRep.fiber_discrete (π : SmRep G) : DiscreteTopology π.fiber.V :=
  ⟨rfl⟩

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

theorem SmRep.isWh_iff {π : SmRep (MGL n K)} {ψ : AddCharacter K}
    {L : π.fiber.V →L[ℂ] ℂ} :
    π.fiber.IsWh ψ L ↔ L.toLinearMap ∈ BZ.wh ψ π :=
  ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u.val u.property⟩

variable [IsMatrixLie (MGL n K)]

/-- Archimedean Hilbert representation as a fiber. -/
abbrev HilbRep.archFiber (π : HilbRep (MGL n K)) : Fiber (MGL n K) where
  V := π.Smooth
  act := {
    toFun g := (π.sρ g).toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl
  }
  test x := π.KFinite (MGL.maxK n K) x

theorem HilbRep.isWh_arch_iff {π : HilbRep (MGL n K)} {ψ : AddCharacter K}
    {L : π.archFiber.V →L[ℂ] ℂ} :
    π.archFiber.IsWh ψ L ↔ L ∈ Arch.wh ψ π :=
  Iff.rfl

end OAI.NumberTheory.Langlands
