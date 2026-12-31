module

public import OAI.NumberTheory.Langlands.LevelSetupAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.TapePrimes

/-! # Normalizing tape multiplier -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem LevelSetupAPI.proof : LevelSetupAPI := by
  let := TapeMap.PhaseAPI.proved
  let := Arith.HaveTiltTrick.proved
  constructor
  intro G _ _ _ _ _ L R P t l m _ h hf
  let e := (infinite_of_isSparse_compl h.tape.sparse).natEmbedding
  have := Arith.HaveTiltTrick.ambient (fun n => P.place (e n)) fun i j hij =>
    h.tape.places.coprime (e i).property (e j).property
      (Subtype.val_injective.ne (e.injective.ne hij))
  have p := h.tape.mult_pos
  have hi := inv_pos.mpr p
  let w := t.mult⁻¹ * t.mult⁻¹
  let A := t.T w
  have hw : 0 ≤ w := (mul_pos hi hi).le
  have hn : A.Neutral := h.tape.neutral hw
  have r : A.rank = t.mult⁻¹ := (h.tape.rank hw).trans (mul_inv_cancel_left₀ p.ne' _)
  have pos := r.symm ▸ hi
  exact ⟨_,l.amplify A,rfl,TapeMap.PhaseAPI.phase_amplify hn pos h,
    TapeMap.TapeAPI.full_amplify hn pos hf,
    show A.rank * t.mult = 1 by rw [r,inv_mul_cancel₀ p.ne']⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
