module

public import OAI.NumberTheory.Langlands.Rack.Defs

/-!
# Transfer principle: statement

Joint tests yield exact averaged transport maps on each whole row.
A map sends arbitrary families of points over the sample space to points,
taking each family prescribed by the joint tests precisely to its value at the
center. It preserves constants, rank, order, and shifts, and contracts gaps.
No functoriality of these maps *across* rows is asserted or needed.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

variable {Ω : Type*}

/-- A gap-contracting transfer map for one Jensen comparison.

Only specified on bounded families, unconstrained elsewhere.
The orientation for passing a prescribed input is `T x = x J.center`.
-/
structure Transfer (J : JensenTest Ω) (X : Type*) [Lattice X] [Ranked X] [BT X] [MetricSpace X] where
  toFun : (Ω → X) → X
  map_const (z : X) : toFun (fun _ ↦ z) = z
  gap_le {x y} (bx : HasBound x) (by' : HasBound y) :
    gap (toFun x) (toFun y) ≤ J.source (fun s ↦ gap (x s) (y s))
  rank {x} (bx : HasBound x) : rk (toFun x) = J.source (fun s ↦ rk (x s))
  map_shift {x} (bx : HasBound x) {h} (hh : h ∈ J.h) :
    toFun (fun s ↦ shift (x s) (h s)) = shift (toFun x) (h J.center)

namespace Transfer
variable {J : JensenTest Ω} {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X]

instance : CoeFun (Transfer J X) (fun _ ↦ (Ω → X) → X) := ⟨toFun⟩

attribute [simp] map_const

end Transfer

universe u v

/-- Transfer theorem, at universe levels `u` for rows and `v` for samples. -/
class TransferWorks : Prop where
  result {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {J : JensenTest Ω}
      {S : LMS C} {g : Gens S Ω} :
    Joint J S g → ∀ A, ∃ T : Transfer J (S A),
      ∀ ⦃x⦄, In J S g x → T x = x J.center

end OAI.NumberTheory.Langlands.Rack
