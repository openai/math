module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Round

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)

def mask (z : C.grid × D.grid × D.grid) : D.grid × D.grid :=
  (P.up.col z.2.2 z.2.1, P.up.col z.2.2 (P.up.col (P.stitch z.1) (P.spin z.2.1)))

@[fun_prop] lemma continuous_mask : Continuous P.mask := by unfold mask; fun_prop

def derivative (z : C.grid × D.grid × D.grid) : D.grid × D.grid :=
  (z.2.2 + z.2.1, z.2.2 + (P.stitch z.1 + P.spin z.2.1))

lemma tilt_mask : Tilt (pitch s) P.mask P.derivative := by
  unfold mask derivative
  refine Tilt.pair (P.up.tilt_col ?_ ?_) (P.up.tilt_col ?_ (P.up.tilt_col ?_ ?_))
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => P.stitch_add ..)
  · exact .of_add (fun _ _ => P.spin_add ..)

lemma derivative_surjective : Function.Surjective P.derivative := by
  rintro ⟨a,b⟩
  obtain ⟨x,y,h⟩ := P.cover (b-a)
  refine ⟨(x,y,a-y), ?_⟩
  simp only [derivative, sub_add_cancel, Prod.mk.injEq]
  refine ⟨trivial, ?_⟩
  rw [show (a-y)+(P.stitch x + P.spin y) = (P.stitch x + (P.spin y-y)) + a by abel,
      h, sub_add_cancel]

lemma cast_mask (z : C.grid × D.grid × D.grid) :
    t.castUp ((P.up.aim (P.mask z).1)⁻¹ * P.up.aim (P.mask z).2) =
      t.castDown (P.down.aim (P.round z.1)) := by
  simp only [mask, Surface.aim_col]
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,t.castUp_mul,map_inv,
    P.aim_spin,mul_inv_cancel_right,P.cast]

lemma χ_mask (z : C.grid × D.grid × D.grid) :
    P.up.χ (P.mask z).1 * star (P.up.χ (P.mask z).2) =
      star (P.down.χ (P.round z.1)) := by
  have e : P.up.χ (P.mask z).2 = P.up.χ (P.mask z).1 * P.down.χ (P.round z.1) := by
    simp only [mask,Surface.χ_col,P.χ_spin,P.χ_stitch,P.χ_round]
    rw [mul_assoc,mul_comm (P.down.χ z.1)]
  rw [e, star_mul', ← mul_assoc, Surface.χ_unit, one_mul]

theorem matches_pair : t.Matches P.up.W P.down.W := by
  refine Flight.Matches.iff.mpr fun f hf => ?_
  rw [Surface.pair _ (by fun_prop), Surface.eval _ (by fun_prop),
    ← P.tilt_mask.eval (D.contract.prod D.contract)
      P.continuous_mask P.derivative_surjective (by fun_prop),
    ← P.tilt_round.eval C.contract P.continuous_round (fun x => ⟨x,rfl⟩) (by fun_prop)]
  simp only [← mul_assoc, P.cast_mask, P.χ_mask]
  rw [flat_pair (by fun_prop)]
  simp_rw [flat_const]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
