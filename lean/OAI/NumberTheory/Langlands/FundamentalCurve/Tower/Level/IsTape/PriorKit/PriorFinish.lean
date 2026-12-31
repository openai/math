module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorError
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorComm
import OAI.NumberTheory.Langlands.FundamentalCurve.TightOrigin
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-! From a sharp kit to Prior. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l} (k : PriorKit hl)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open _root_.MeasureTheory
variable [HaveCompactArc] [HaveCanSpec]

theorem prior_of_kit (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    {χ : L.CompactPt} (hχ : χ.label = some p)
    {C : Profile.Cell L.K} (hC : L.Whole χ p C)
    {b ε δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ) (hε : t.mult * δ ≤ ε)
    (mass : L.unary.mass k.E = 1) (sharp : k.Sharp χ (logPrime p * b + δ))
    (fit : ∀ {a}, 0 ≤ a → k.Fits (C.layer a) (C.layer (a+b))) :
    Nonempty (hl.PriorLift q p χ C b ε) := by
  have z := fit (le_refl 0)
  rw [zero_add] at z
  refine ⟨{ E := k.E
            mass := mass
            shift := fun _ => k.shift q _ _
            arrow := fun _ => k.arrow ..
            residue_arrow := fun _ => sharp.residue_arrow ..
            jet := fun h _ => carries (fit h) hq
            land := fun ha => k.lands z (by simp)
              (Profile.Cell.layer_mono le_rfl (le_add_of_nonneg_left ha)) _ q
            endom := fun ha _ => k.comm_endom (fit ha) hq hp _
            invariance := fun _ _ hg => k.invariance _ _ _ (hg _)
            rest := ?_
            ker_le := ?_ }⟩
  · intro a ha
    have hi := χ.integrable_fiber (C.layer a)
    refine (sharp.error (fit ha) hq (by simpa [hχ]) (m := fun y => (C.layer a).fiber χ y - δ)
      (hi.sub (integrable_const _)) ?_).trans ?_
    · rw [hχ]
      filter_upwards [layer_fiber hC ha, layer_fiber hC (add_nonneg ha hb)] with y e e'
      rw [mass, mul_one, e, e', max_eq_left (add_nonneg (mul_nonneg (logPrime_pos _).le hb) hd)]
      simp only [Arc.spot, Set.indicator]
      split
      · exact le_max_of_le_left (by rw [mul_add]; linarith)
      · exact le_max_of_le_right (by simpa)
    · rw [integral_sub hi (integrable_const _), χ.integral_fiber, mass]
      simpa
  · intro a d ha had
    exact k.comm_rest (fit ha) (fit (ha.trans had)).le
      (Profile.Cell.layer_mono le_rfl had)
      (Profile.Cell.layer_mono le_rfl (add_le_add had le_rfl)) hq

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
