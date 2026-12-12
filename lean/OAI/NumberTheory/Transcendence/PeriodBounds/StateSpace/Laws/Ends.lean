module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Gate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Additional details: cost of borrows near ends in slicing; varying representatives
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter Topology

class EndsFacts : Prop where
  cost [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
    ∀ (s : t.Span) {S} {x : StateSpace A t ι}, x.Close a S →
      ∀ {n}, b.Ready S n → ∀ {B : DigitBand ι}, radial n ≤ B → ∀ c : ι → ℤ,
        let e := (B.cut c).split
        let q := e.prodCongr e
        let v := x.restrict B ⊠ A.anchor (Labels B) s
        ((∀ i, c i ≤ -(n:ℤ)) →
          dist (run q (run (diffChart _) v)) (run (diffChart _) (run q v)) ≤ b.fee n) ∧
        ((∀ i, (n:ℤ) ≤ c i) →
          dist (run q (run (ThermalShift.firstChart _) v)) (run (ThermalShift.firstChart _) (run q v)) ≤ b.fee n)
  representatives [Digit] {ι : Type} [Finite ι] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {J : Type} {l : Filter J} {B : J → DigitBand ι} (h : Tendsto B l atTop)
      {x : StateSpace A t ι} {u : (j : J) → A (Labels (B j))}
      (hx : Tendsto (fun j => AmbientSpace.embed t (u j)) l (𝓝 x.val)) :
    (∀ s : t.Span,
      Tendsto (fun j => AmbientSpace.embed _ (Arena.lowOut (u j) (A.anchor _ s))) l
        (𝓝 (x.sliceLow s).val) ∧
      Tendsto (fun j => AmbientSpace.embed _ (Arena.highOut (u j) (A.anchor _ s))) l
        (𝓝 (x.sliceHigh s).val)) ∧
    (∀ {y : StateSpace A t ι} {v : (j : J) → A (Labels (B j))},
      Tendsto (fun j => AmbientSpace.embed t (v j)) l (𝓝 y.val) →
      Tendsto (fun j => AmbientSpace.embed _ (Arena.lowOut (u j) (v j))) l (𝓝 (x.lowOut y).val) ∧
      Tendsto (fun j => AmbientSpace.embed _ (Arena.highOut (u j) (v j))) l (𝓝 (x.highOut y).val))

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
