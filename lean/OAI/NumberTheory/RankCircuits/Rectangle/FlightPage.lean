/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Params
variable (z : Params)

/-- Invariant along inertia orbits. -/
@[internal] def Coherent {p : HPrime} (A : z.localMat p) : Prop :=
  ★[k := z.k](∀ v : FinEmb k.K p, ∀ g σ, IsInertia v g → A v (g * σ) = A v σ)

/-- Exponent to clear separated lattice into canonical. -/
@[internal] def sepBill (s : Slot) (p : HPrime) : ℕˢ :=
  2 * s.m z.n * ★[d := z.k.diff p, l := p.log](⌈d / l⌉₊)

/-- Exponent to clear ratio lattice into separated. -/
@[internal] def ratioBill (s : Slot) : ℕˢ := s.m z.n

end Params

/-- Laws for `Flies`. Think: local matrix sends one lattice into
the other. `Sub` is `Flies` for identity matrix. -/
class FlightPage (z : Plates plain) : Prop where

  flies_zero (s p m n) : z.Flies s p m n 0

  flies_add {s p m n A B} :
    z.Flies s p m n A → z.Flies s p m n B → z.Flies s p m n (A+B)

  flies_neg {s p m n A} :
    z.Flies s p m n A → z.Flies s p m n (-A)

  flies_mul {s p m n o A B} :
    z.Flies s p n o A → z.Flies s p m n B → z.Flies s p m o (A*B)

  flies_res {s t p m n A} :
    z.Live s → t ≤ s → z.Flies s p m n A → z.Flies t p m n A

  flies_ok {s p m n A} :
    z.Flies s p m n A → z.OkLocal (z.vertical p (z.powMat p (m.shift-n.shift)) * A)

  flies_sep {p : HPrime} {m n : Mode} {A : z.localMat p} :
    z.OkLocal A → m.shape ≤ n.shape → n.IsSep → n.shift ≤ m.shift →
      ∀ s, z.Flies s p m n A

  flies_coherent {p : HPrime} {m n : Mode} {A : z.localMat p} :
    z.OkLocal A → z.Coherent A → m.shape ≤ n.shape → n.shift ≤ m.shift →
      ∀ s, z.Flies s p m n A

  flies_twist (s p m e) : z.FliesV s p m (m.twist e) (z.powMat p e)

  sub_shape {m n : Mode} :
    m.shape ≤ n.shape → n.shift ≤ m.shift → ∀ s p, z.Sub s p m n

  sub_sep (s p) :
    z.Sub s p (Mode.sep.twist (z.sepBill s p)) .canon

  sub_ratio (s p) :
    z.Sub s p (Mode.ratio.twist (z.ratioBill s)) .sep

namespace Plates
export FlightPage (flies_zero flies_add flies_neg flies_mul flies_res flies_ok flies_sep
  flies_coherent flies_twist sub_shape sub_sep sub_ratio)
end Plates

end OAI.NumberTheory.RankCircuits.Square
