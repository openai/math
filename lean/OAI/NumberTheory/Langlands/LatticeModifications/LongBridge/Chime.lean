module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Charge

/-! Bill naturality through one aperture. Low API. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
variable [Serre.Available.{0}]

class Chime : Prop where
  assembly
    {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I} (ci : U.CI)
    {d : WheelDial U p}
    {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {b : Pane.Law}
    {j : ℚ} (ok : b.ok j) {a : Batch B.N} {x : Chest A d a}
    (live : x.Live) (view : x.prism.film.View μ b) :
    ∃ K : A → Sb x.cash, ∀ Ω,
      Assembly Ω K (fun m => μ m * d.W * b.B j) (x.beta Ω j)
  joint
    {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I} (ci : U.CI)
    {d : WheelDial U p}
    {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
    {j : ℚ} {a : Batch B.N} {x : Chest A d a}
    (rx : x.Ready μ j)
    {Z} {u v : Mor (x.delta Ω j) Z} :
    (∀ m, x.beta Ω j m ≫ₐ u = x.beta Ω j m ≫ₐ v) → u = v
  natural
    {I : Type} {B : Machine I} {p : Lamps B} {U : UFrame I} (ci : U.CI)
    {d : WheelDial U p}
    {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A} {s : Scope μ Ω}
    {c : Clock} (time : c.Valid)
    {j : ℚ} (pos : 0 < j)
    {a b : Batch B.N} {x : Chest A d a} {y : Chest A d b} {f : Tape B a b}
    (rx : x.Ready μ j) (ry : y.Ready μ j)
    {H H'} (hx : x.Hooks c s j H) (hy : y.Hooks c s j H')
    (earns : x.Earns y f)
    (pays : ∀ k, Covers s k (fun t => (wireMap U p f).push (H t (k t))) (fun t => H' t (k t)))
    (m : A) :
    x.map y f ≫ₐ y.beta Ω j m = x.beta Ω j m ≫ₐ x.deltaMap Ω j y f

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
