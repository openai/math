module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GLiftMarkers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.EN.Physical
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag

/-!
# Law and clarity of winding markers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections EN Arith ProbabilityTheory

variable {R : Arith} [HaveSys] [R.Coherent] {N : Sky finiteKit R}
    (G : GLift N) {D E : Lab finiteKit} (r : Piece D E)

lemma mark_same (s : Piece D E) (h : ∀ x y, r x = r y ↔ s x = s y) :
    (markers G).mark r = (markers G).mark s :=
  congrArg (G.flag 1) (readLine_eq _ r s h (by positivity))

variable [G.Sound]

lemma mark_law (hr : HasRate N.gen 1) (h : 1 < Nat.card E) :
    ((markers G).mark r).toScore.law = gaussianReal 0 1 := by
  have hp : 0 < √(Real.log (Nat.card E)) := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast h))
  unfold markers
  rw [G.law_flag,← readLine_zero N.gen r,dist_readLine,hr E,one_mul,sub_zero,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  simp

lemma mark_clear : ((markers G).bundle D).ClearRay ((markers G).mark r).toScore := by
  let := G.blue
  let t := (√(Real.log (Nat.card E)))⁻¹
  let x := readLine N.gen r t
  have hx : N.height x = 0 := by
    let W := N.world Empty.elim
    change W.height (readLine W.gen r t) = 0
    rw [readLine, anchor, WorldLaw.height_push, WorldLaw.height_tens, WorldLaw.height_warm,
      WorldLaw.height_zero, WorldLaw.height_zero, add_zero]
  change (G.row 1 D).bdl.ClearRay (G.flag 1 x)
  by_cases he : x = 0
  · rw [he, G.flag_zero]
    exact (G.neutral ..).clearRay_const 0
  intro s
  simpa [hx,Bundle.Clear] using G.level 1 x he s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
