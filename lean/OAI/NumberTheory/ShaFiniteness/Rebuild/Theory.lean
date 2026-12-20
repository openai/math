module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Pack

/-!
# Bin reconstruction

Given a measured array of ever-thinner bins (as specified in `Pack`),
construct a new folded square, with:

* transfer of good bin cuts, preserving rank-lattice operations,
  tensor symmetry and surviving gates;
* semicontinuity of vertical degree on the bounded domain, including
  with additional charges;
* matching value functions for such charges;
* budget control given by credits (fee potential increments).

This implements reconstruction in `ops`, in a form useful for combined
twist/slice as well as compactness. The class here packages results
to keep imports light.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

/-- Cut lifting. -/
structure Lift (S : Square D) where
  lift : P.Cuts → S.tape.Cut
  len_lift {X} (h : P.Good X) : Tendsto (P.wt X) ultra (𝓝 (P.m * len (lift X)))
  lift_lo : lift P.lo = ⊥
  lift_hi : lift P.hi = ⊤
  lift_inf {X Y} (h : P.Good X) (k : P.Good Y) : lift (X ⊓ Y) = lift X ⊓ lift Y
  lift_sup {X Y} (h : P.Good X) (k : P.Good Y) : lift (X ⊔ Y) = lift X ⊔ lift Y
  lift_gate {X} (h : P.Good X) (g) :
    lift (fun i => ((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (lift X)
  sp {X} (h : P.Good X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) : S.tape.Sp (lift X)

  deg {X} (h : P.Bounded X) {B} (k : P.Valid B) :
    ∃ c, Tendsto (P.score B X) ultra (𝓝 c) ∧
      c ≤ P.m * S.tape.deg (B.instCut lift) (lift X)
  value {B} (k : P.Valid B) (w) :
    Tendsto (P.value B w) ultra (𝓝 (P.m * len (S.tape.sol (B.instCut lift) w)))

/-- Reconstructed folded square. -/
structure Transfer (S : FS D) extends P.Lift S.toSquare where
  fine {X} (h : P.Bounded X) : S.Fine (lift X)
  fee {f : Fee D} (h : f.Valid S.menu) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε

end Pack

class RebuildTheory : Prop where
  rebuild {D : Script} (P : Pack D) {M : Menu} (h : P.Fits M) :
    ∃ S : FS D, S.menu = M ∧ Nonempty (P.Transfer S)

end OAI.NumberTheory.ShaFiniteness
