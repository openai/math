module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Catalyst.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Thermal

/-!
# Finite presentation

`comp:row`, data, predicates and input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- The extra data in a finite presentation. -/
structure Stage (ι B : Type) where
  a : Catalyst ι B
  b : Box ι

variable {ι B : Type} [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}

namespace Stage

/-- Good stage (assuming separately valid message and valid marking). -/
structure Valid (s : Stage ι B) (w : Msg ι B M) (J : Mark ι B D) : Prop where
  covers : s.a.Covers (grid (s.b.mesh w.σ) B) J
  supports : s.b.Supports w.smooth
  mem (v : M) : w.m v ∈ grid (s.b.mesh w.σ) B

/-- Full box: box sides are tagless periods. -/
def Full (s : Stage ι B) (σ : ι → ℝ) : Prop :=
  ∀ x ∈ grid (s.b.side σ) B, x.2 = 0 → s.a.q x = 0

variable [Fintype ι]

/-- Coordinate change to signal, noise and message. -/
def coord (s : Stage ι B) (w : Msg ι B M) :
    Lab.Gate ((s.a.C.lab.prod s.b.noise.lab).prod M)
      (s.a.C.lab.prod (s.b.noise.lab.prod M)) where
  toEquiv := {
    toFun x :=
      (x.1.1 + s.a.q (w.m x.2 + (s.b.point w.σ x.1.2, 0)), x.1.2, x.2)
    invFun x :=
      ((x.1 - s.a.q (w.m x.2.2 + (s.b.point w.σ x.2.1, 0)), x.2.1), x.2.2)
    left_inv _ := Prod.ext (Prod.ext (add_sub_cancel_right ..) rfl) rfl
    right_inv _ := Prod.ext (sub_add_cancel ..) rfl
  }
  isMap' := True.intro

/-- Input state X on (catalyst, noise), message. -/
def input {H : Geo finiteKit} (s : Stage ι B) (w : Msg ι B M)
    (J : Mark ι B D) (T : ℝ) (x : State H D.lab) :
    State H ((s.a.C.lab.prod s.b.noise.lab).prod M) :=
  push (s.coord w).symm
    (s.a.signal J T x ⊗ₑ s.b.state H w.smooth T)

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
