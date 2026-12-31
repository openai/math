module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Boiler
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

/-! # Fee for a torsion-length component -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Shadow ArithmeticIntersections
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
variable {R : Arith}

/-- On-wire fee, divided by wire size. -/
def Boiler.fee (e : W.Boiler R) (ℓ : Arith.TorsionLength R)
    {X : W.C} (f : Mor X X) : ℝ :=
  (ℓ.pole ((e.bundle X).form) ((e.bundle X).form) (e.take f)).toReal / W.size X

namespace Frame

variable (F : W.Frame d) (e : W.Boiler R) (ℓ : Arith.TorsionLength R)

/-- Agreement of a pool fee with the on-wire fee on rational operators. -/
def Agrees (g : d.R → ℝ) : Prop :=
  ∀ (w : P.Word) (f : Mor w.obj w.obj), W.score.rat f → g (F.put w f) = e.fee ℓ f

def fee : d.R → ℝ :=
  F.lift (fun _ => e.fee ℓ)

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
