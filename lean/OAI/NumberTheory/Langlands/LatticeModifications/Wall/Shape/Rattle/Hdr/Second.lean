module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hdr
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends

/-!
# Exchange peak criterion

`Meets`: an edition keeping both full horizontal price lists,
with the second shifted by the price correction divisor.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance Lab

namespace Shape.Rattle.Hdr

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
    {σ τ ρ : Type}

structure SecondInto [Finite τ]
    (h : r.Hdr A) (E : A.Edition ρ) (d : Dial r.dst τ)
    (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) : Prop where
  nonneg {w} : 0 ≤ w → 0 ≤ rx f w
  lit {w} : 0 ≤ w → w ≠ 0 → rx f w ≠ 0
  eq {O} (X : A.Cell O) (hx : h.On X) (w) :
    E.price X (rx f w) = h.right X hx (d.width w ∘ r.perm)

structure Meets [Finite σ] [Finite τ]
    (h : r.Hdr A) (dA : Dial S σ) (dB : Dial r.dst τ) (E : A.Edition ρ)
    (g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)) (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) : Prop where
  valid : E.Valid
  sends : E.Sends h.toHeat
  on {O} {X : A.Cell O} : E.ok X → h.On X
  left : (A.chamber dA).Into E g
  right : h.SecondInto E dB f

end Shape.Rattle.Hdr
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
