module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Price catalogs

A family of venues, with routes along which to read them with a common set of labels.
Its Book (defined separately) is a single venue obtained by bounded ultraproduct at
the given fares, possibly at faces of the given tubes.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Filter Topology DG

variable {I ι : Type}

structure Catalog (U : UFrame I) (L : Lab ι) where
  idx : I → Type
  M : ∀ i, Lab (idx i)
  A : ∀ i, Venue (M i)
  path : ∀ i, Route ι (idx i)
  scale : I → ℝ := fun _ => 1

namespace Catalog

variable {U : UFrame I} {L : Lab ι} (B : Catalog U L)

structure Lot (d : ℕ) (i : I) : Prop where
  finite : Finite (B.idx i)
  bench : (B.A i).P.Bench d
  safe : (B.path i).Safe L (B.M i)
  pos : 0 < B.scale i

structure Stock (d : ℕ) : Prop where
  ci : U.CI
  finite : Finite ι
  lot : ∀ᶠ i in U.f, B.Lot d i

abbrev C (i : I) := (B.A i).C

def basePrice (i : I) := (B.A i).P.price (B.M i).base

def bid (z : ι → ℂ) (i : I) (X : (B.C i).Obj) : Fare :=
  B.scale i • (B.A i).P.fare (B.path i z) X

/-- Boundedness condition for the Book at `z`. -/
structure Bulk (z : ι → ℂ) (X : ∀ i, (B.C i).Obj) : Prop where
  band : ∃ a b, ∀ᶠ i in U.f, (B.basePrice i).Ioc a b (X i)
  mass : ∃ k, ∀ᶠ i in U.f, (B.bid z i (X i)).m ≤ k

def Neg (z : ι → ℂ) (X : ∀ i, (B.C i).Obj) : Prop :=
  Tendsto (fun i => (B.bid z i (X i)).m) U.f (𝓝 0)

end Catalog

/-- The conditions defining a bounded ultraproduct. -/
structure Press (C : I → DGCat.{0}) where
  Bulk : (∀ i, (C i).Obj) → Prop
  Neg : (∀ i, (C i).Obj) → Prop

namespace Catalog

variable {U : UFrame I} {L : Lab ι} (B : Catalog U L)

/-- Canonical choice of conditions on Book objects. -/
def canon : Press B.C := ⟨B.Bulk L.base, B.Neg L.base⟩

/-- We may alternatively press a Book using equivalent conditions. -/
structure Accepts (P : Press B.C) : Prop where
  bulk (X) : P.Bulk X ↔ B.Bulk L.base X
  neg (X) : P.Bulk X → (P.Neg X ↔ B.Neg L.base X)

theorem accepts : B.Accepts B.canon := ⟨fun _ => .rfl, fun _ _ => .rfl⟩

variable {κ J : Type}

/-- Restriction along a further route. -/
def along (N : Lab κ) (p : Route κ ι) : Catalog U N :=
  ⟨B.idx, B.M, B.A, fun i => (B.path i).comp p, B.scale⟩

def reindex {V : UFrame J} (r : V.Reindex U) : Catalog V L :=
  ⟨fun j => B.idx (r j), fun j => B.M (r j), fun j => B.A (r j),
    fun j => B.path (r j), fun j => B.scale (r j)⟩

/-- Families over the same cone with no scale adjustment. -/
def family (U : UFrame I) (A : I → Venue L) : Catalog U L where
  idx _ := ι
  M _ := L
  A := A
  path _ := Route.id ι

/-- Constant family. -/
def single (U : UFrame I) (A : Venue L) : Catalog U L :=
  family U fun _ => A

end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
