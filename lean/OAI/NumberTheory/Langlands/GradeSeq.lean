module

public import OAI.NumberTheory.Langlands.CutSeq
public import OAI.NumberTheory.Langlands.GradeSys.Patch

/-!
# Grade systems with limiting windows

Ultralimit packaging for Paper 7. A width is given by a positive real sequence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

universe u

variable {I : Type*}

/-- Exact (a.e.) subdivision of windows of width `w` into equal layers of width `v`. -/
structure WidthDiv (U : UFrame I) (w v : I → PosReal) where
  n : I → ℕ+
  eventually_eq : ∀ᶠ i in U.f, (w i).val = (n i : ℕ) * (v i).val

/-- A grade system at each index, of bounded mass. -/
structure GradeSeq (U : UFrame I) where
  sys : I → GradeSys.{u}
  bound : ∃ C, ∀ᶠ i in U.f, (sys i).mass ≤ C

variable {U : UFrame I}

/-- Batch giving equal weight to each layer. -/
abbrev WidthDiv.batch {w v} (D : WidthDiv U w v) : Batch U := Batch.uniform U D.n

namespace GradeSeq

/-- Limiting window context. -/
@[reducible]
def win (X : GradeSeq U) (w : I → PosReal) : CutSeq U where
  box i := (X.sys i).win (w i)
  bound := by simpa only [GradeSys.rk_top] using X.bound

/-- A sequence of grade-system embeddings, used for plain copies. -/
structure Hom (X Y : GradeSeq U) where
  atIndex (i : I) : (X.sys i).Hom (Y.sys i)

variable {X Y : GradeSeq U}

/-- A sequence of marker presentations over a plain copy.
This yields a rank hom on each limiting window satisfying `Full`. -/
structure Patch (H : Hom X Y) (B : Batch U) where
  atIndex (i : I) : GradeSys.Patch (H.atIndex i) (B.shares i)

/-- The rank missed is negligible on the limiting window. -/
def Patch.Full {H : Hom X Y} {B : Batch U} (P : Patch H B) (w : I → PosReal) : Prop :=
  Tendsto (fun i => (P.atIndex i).miss (w i)) U.f (nhds 0)

end GradeSeq

end OAI.NumberTheory.Langlands
