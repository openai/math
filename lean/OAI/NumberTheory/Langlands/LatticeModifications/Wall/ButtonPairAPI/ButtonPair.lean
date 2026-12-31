module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Polar

/-! Pair probes for buttons (also the double button display). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Sampling

structure ButtonPairAPI : Prop where
  single {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} (x : C.Framed) {ι : Type} (e : S.Rung ≃ ι) :
    PairTest fun t z w => C.Near (.const t) (x.button (z ∘ e)).strings (x.button (w ∘ e)).strings
  double {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} (x : C.Framed) {σ : Type} (e : S.Rung ≃ σ) :
    PairTest fun t (z w : S.Rung ⊕ σ → unitBall F.K) =>
      let zc := x.button (z ∘ Sum.inl)
      let wc := x.button (w ∘ Sum.inl)
      let zs := zc.button (z ∘ Sum.inr ∘ e)
      let ws := wc.button (w ∘ Sum.inr ∘ e)
      C.Near (.const t) zc.strings wc.strings ∧ C.Near (.const t) zs.strings ws.strings

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
