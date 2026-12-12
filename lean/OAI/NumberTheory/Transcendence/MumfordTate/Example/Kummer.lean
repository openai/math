module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.KummerDefs

/-!
# The Kummer system via geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Cell Groups Matrix MumfordTate MixedTate AlgebraicGeometry
namespace Cell.Frames

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}
variable {n m : Type}
variable (r : X.Frames s i n) (e : n ≃ m)

private lemma rd (a) : (r.reindex e).d a = r.d (e.symm a) := by
  simp [reindex]

private lemma rb [HBFinite] : (r.reindex e).bcBasis = r.bcBasis.reindex e := by
  ext
  simp [bc,reindex,bcBasis_apply]

variable [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]

private lemma rp [Geo.Comparison] (a b) :
    glDual (r.reindex e).period a b = glDual r.period (e.symm a) (e.symm b) := by
  simp only [glDual_val, transpose_apply, period_inv_apply, rb, rd]
  simp

end Cell.Frames

namespace MumfordTate.Example

private def two : Option Unit ≃ Fin 2 where
  toFun i := i.elim 0 (fun _ => 1)
  invFun := ![none, some ()]
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem KummerFrames.assemblyStep [DlogTheory] : KummerFrames := by
  intro k _ s x z h
  let L : Choice s (fun _ : Unit => x) := ⟨fun _ => z, fun _ => h⟩
  obtain ⟨r,hw,hr⟩ := L.exists_frames
  have e : glDual r.period = (system L.logs).P := congrArg RSys.P hr
  have d (i) : (TMatrix.step 0 z).deg i = (matrix L.logs).deg (two.symm i) := by
    rw [TMatrix.step_deg]
    fin_cases i <;> rfl
  refine ⟨r.reindex two, (TMatrix.step 0 z).align_frames_dual _ ?_ ?_ ?_⟩
  · apply Units.ext
    change _ = (kummer z).P.val
    rw [kummer_P]
    ext i j
    rw [Frames.rp,e]
    fin_cases i <;> fin_cases j <;> rfl
  · intro a
    rw [Frames.rd,d]
    exact hw.weight _
  · intro a
    rw [Frames.rd,d]
    exact hw.hodge _

end MumfordTate.Example

end OAI.NumberTheory.Transcendence
