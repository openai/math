module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom

/-!
# Finiteness statement (characteristic zero)

We package finiteness and invariance under alg closed field extensions
for finite constant coefficients, including fields which needn't embed
into ℂ. Will follow by a Lefschetz principle from Artin comparison.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

class EtFinite : Prop where
  finite {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} (f : X ⟶ Sp K) [IsSFT f] {n : ℕ} [NeZero n] (i : ℤ) :
    Finite (Et.cohom (ZMod n) X i)
  invariance {K L : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] {X Y : Scheme.{0}}
    {f : X ⟶ Sp K} [IsSFT f] {g : Y ⟶ Sp L} {i : Sp L ⟶ Sp K} {p : Y ⟶ X}
    (sq : IsPullback p g f i) (n : ℕ) [NeZero n] :
    (Et.pull (ZMod n) p).Qiso

end OAI.NumberTheory.Transcendence
