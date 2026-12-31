module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchSlopes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchRedeem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.Token.LatchMonoid
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchWeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Purifying the wire ticket via a tensor square
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Tower.Level

variable {L : T.Level}

private theorem enclose [SlopeKit B.R] [Spot B.R]
    (u : L.H.Isogeny) {a b : L.CompactPt → ℝ}
    (fa : ∀ x, 0 ≤ a x) (fb : ∀ x, 0 ≤ b x)
    (k : Band L u.rank u.loss a b) (z : L.transverse u.loss = 0) :
    L.Envelope u a b := by
  have fromOn : FromOn u.tgt u.loss := ⟨_, Sb.proj_epic _⟩
  refine ⟨z,fun x => ?_,fun x => ?_⟩
  · rw [x.test_lower,(low x (fa x) (less x fromOn 0)).mp (fun _ => k.lower x)]
    exact (x.eval.trace_bundle ((i L).bundle u.tgt) (a x)).trans (by
      rw [max_eq_left (fa x)]
      exact congrArg (· * a x) ((i L).rank_eq u.tgt.gen))
  · exact (x.test_upper u (fb x)).mpr
      ((x.eval.done_iff ..).mpr (k.upper x (fb x) le_rfl))


variable [B.Valid] [T.Valid] [HaveCompact] [HavePointCore]
variable [TotalOnKit B.R] [SlopeTensor B.R] [Spot B.R]
variable [SecondCountableTopology T.K] [Dial.Normal L] [Rung.Stations L] [L.wires.Laws]

public theorem supply (p : ProfileMonoid (Token L.wires)) : L.EnvelopeSupply where
  sandwich V {a b} ca cb fa fb off _ c supp gap := by
    obtain ⟨X,hx,f,hf,hiso,k⟩ :=
      (token_iff fb).mp (p.interpolate c ca cb fa supp fb gap)
    let D := fee (L.wire X) (L.wire X) f
    have : IsTorsion D := fee_torsion hf.rat hiso
    have d : FromOn (L.wire X) D := fee_fromOn ..
    let e := L.H.obj.iso (L.wireMul X X)
    have sq : FromOn (L.wire (X ⊗ₒ X)) (D ⊗ₒ D) := by
      obtain ⟨q,hq⟩ := d.tensor d
      exact ⟨_, e.inv_epic.seq hq⟩
    obtain ⟨u,tgt,⟨r⟩⟩ := sq.kernel
    have one : u.rank = 1 := by
      rw [Isogeny.rank,tgt]
      exact (L.H.rank_iso (L.H.gen.iso (L.wireMul X X)).symm).trans
        ((L.H.rank_tensor ..).trans
          (show (L.wire X).rank * (L.wire X).rank = 1 by rw [hx,one_mul]))
    suffices env : L.Envelope u a b from
      ⟨u,one,⟨_,tgt⟩,env,slopes V ca cb fa fb off ⟨_,tgt⟩ env⟩
    apply enclose u fa fb
    · rw [one]
      exact k.square.mirror (fun _ h => h.iso_eq r)
    · rw [L.isBoundedSize_transverse.iso r]
      refine le_antisymm (le_of_not_gt (fun pos => ?_))
        (L.isBoundedSize_transverse.nonneg _)
      rw [L.transverse_eq] at pos
      obtain ⟨x,hx,h⟩ := L.exists_wandering_of_residual_pos pos
      exact h.ne' (k.wander x hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

