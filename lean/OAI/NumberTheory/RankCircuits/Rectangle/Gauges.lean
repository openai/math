/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tail
public import OAI.NumberTheory.RankCircuits.Rectangle.TensorLift
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096

open Classical

/-- Divisibility against arbitrary units specializing to 1. -/
def UniversalOrder {L J : Type} [Finite L] (A B : Matrix L L ℤ) (label : L → J)
    (k : L → ℤ) (h : ℕ) : Prop :=
  letI := Fintype.ofFinite L
  ∀ (R : Type) [CommRing R] (I : Ideal R) (ξ : J → Rˣ), (∀ j, (ξ j - 1 : R) ∈ I) →
    ∀ i j, (A.map (Int.castRingHom R) *
      Matrix.diagonal (fun l => ((ξ (label l) ^ k l : Rˣ) : R)) *
      B.map (Int.castRingHom R)) i j ∈ I ^ h

def TensorUnit {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (f : Gal(K/ℚ) → K) : Prop :=
  TensorLift p f ∧ ∀ σ (v : FinEmb K p), ‖v (f σ)‖ = 1

namespace NF

@[internal] def TensorUnit (k : NF) (p : HPrime) (f : k.Gal ⟶ᵢ k.K) := ★(Square.TensorUnit p f)

end NF

namespace Params
variable (z : Params)

@[internal] def intSquare : NSA.Obj := ★[L := z.L](Matrix L L ℤ)

@[internal] def fromInt (A : z.intSquare) : z.mat :=
  ★(A.map (Int.castRingHom _))


theorem ok_fromInt (A : z.intSquare) : z.OK (z.fromInt A) := by
  standardize; exact fun _ _ => isIntegral_intCast _

variable {J : NSA.Obj.{0}}

@[internal] def HasOrder (A B : z.intSquare) (label : z.L ⟶ᵢ J)
    (k : z.L ⟶ᵢ fixed ℤ) (h : ℕˢ) :=
  ★[f := z.finite](letI := f; UniversalOrder A B label k h)

@[internal] def spin (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
    (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.branch :=
  ★(fun σ => Matrix.diagonal (fun l => f (label l) σ ^ k l))

end Params

open HX

/-- Gauge correction on a raw trial, by inverse powers of lifted units. -/
structure Gauges (z : Plates true) : Prop where
  correct {s : Slot} {p : HPrime} {J : NSA.Obj.{0}}
      (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
      (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    z.Live s → z.Has p → (∀ j, z.k.TensorUnit p (f j)) →
    ∃ U : (z.Y s p .sep).Aut,
      U.hom.image (z.changeY s p .canon .sep).range =
        (z.changeY s p .canon .sep).range ∧
      ∀ {A B h}, z.HasOrder A B label k h → ∀ i,
      ((z.verY s p .sep .sep (z.fromInt A)).comp
        (U.hom.comp
        ((z.brY s p .sep .sep (z.spin f label k)).comp
        (z.verY s p .sep .sep (z.fromInt B))))).image
          (z.tailY s p .sep i) ≤ z.tailY s p .sep (i+h)

  sep_surj {s t p} :
    z.Live s → z.Has p → t ≤ s → (z.resY s t p .sep).Surjective

end OAI.NumberTheory.RankCircuits.Square
