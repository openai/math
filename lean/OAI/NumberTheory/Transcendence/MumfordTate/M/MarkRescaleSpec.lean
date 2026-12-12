module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon

/-!
# Rescaling to obtain a good integral model: interface

Part of the alternative construction in Paper 1 §M.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon
open AlgebraicGeometry CategoryTheory Polynomial

/--
We can prepare any prospective beacon with faces from projective space
(to guarantee empty total intersection), for marking including at
a specified prime p. The conclusion is phrased with any choice of
base change, to allow the new affine chart to come from line geometry.
-/
class RescaleTheorem : Prop where
  rescale {α : Type} [Finite α] {r : ℕ} (p : Nat.Primes)
    (d : ℚ[X]) (hz : d.coeff 0 = 0) (ho : d.coeff 1 = 1)
    {F : Cube α ⥤ SFT (Sp ℚ[X])} (b : Beacon F r)
    (proj : ∀ j, IsProjective (F.obj j).π)
    (z : (F.obj Cube.empty).X ⟶ PSpace (Fin (r+2)))
    (w : Fin (r+2) → Set (PSpace (Fin (r+2))))
    (closed : ∀ i, IsClosed (w i))
    (sep : ∀ x, ∃ i, x ∉ w i)
    (faces : ∀ i, b.face i = (z : _ → _) ⁻¹' w i) :
    ∃ a : ℚ, a ≠ 0 ∧ Shape p (C (a⁻¹) * d.comp (C a * X)) ∧
      ∀ (g : ℚ[X] →+* ℚ[X]) (_ : g X = C a * X) {G : Cube α ⥤ SFT (Sp ℚ[X])}
      (h : SFT.CartNat (Sp.map g) G F) (hdvd : X ∣ g X),
        Nonempty ((b.baseChange h hdvd).Model p)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon
