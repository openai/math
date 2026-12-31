module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.FrameEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire

/-! # Map from arithmetic height vectors to stable vectors -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

open Shadow ED Forms ArithmeticIntersections

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}
variable [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k] [KAction W.scalar]
variable {P : Pool W.Live} {M : Model k P}

variable (e : W.Engine R) (s : Scalar R) (F : W.Frame M) (m : Meter k M.R)

structure ToSt (f : s.H →L[ℂ] m.St M) : Prop where
  norm_le (v : s.H) : ‖f v‖ ≤ ‖v‖
  norm_eq : ∀ v ∈ e.visible s, ‖f v‖ = ‖v‖
  read {d} [Fintype d] {X B D p} {ρ : (B : CommAlgCat k) →ₐ[k] W.End X}
      (h : e.Read s D p ρ) (x : d → GaussRat) :
    f (s.vec D (GaussRat.toComplex ∘ x)) = F.vWire m X ρ (p.phi x)

open Classical in
def toSt : s.H →L[ℂ] m.St M :=
  if h : ∃ f, e.ToSt s F m f then h.choose else 0

abbrev HasToSt : Prop := e.ToSt s F m (e.toSt s F m)

theorem hasToSt_of_exists (h : ∃ f, e.ToSt s F m f) : e.HasToSt s F m := by
  rw [HasToSt, toSt, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
