module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Link
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.LossFrame

/-! Local losses on wound markers in the drum. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {v : R.Place} {s : Specialization v} {len : R.C → ℝ}
  (d : Drum R K) (h : M.Valid) {A : Alphabet}

/-- A local loss frame on the drum. -/
def Hoop (s : Specialization v) (len : R.C → ℝ) (M : Mount S R) (A : Alphabet) : Prop :=
  ∃ depth, LossFrame s len d.bundle (M.r.tile A) 1 d.w d.slot d.I (fun _ => d.w) depth

theorem clear_send (x : S.Flag A) : (M.r.tile A).ClearRay (send h x).toScore :=
  fun _ => h.clear _

variable {d}

omit [Ambient R] in
theorem Fits.sup {x y : K.G → S.Flag A} (hx : d.Fits x) (hy : d.Fits y) :
    d.Fits (x ⊔ y) :=
  fun i => ⟨(hx i).1.trans le_sup_left, sup_le (hx i).2 (hy i).2⟩


theorem Hoop.proper (hL : d.Hoop s len M A)
    {x : K.G → S.Flag A} (hx : d.Fits x) :
    s.ProperLoss len (d.shell M A) (d.strands h x) := by
  obtain ⟨_, hf⟩ := hL
  exact hf.proper (A := fun i => (send h (x i)).toScore) (fun i => (hx.send h i).2)

theorem Hoop.noOverlap (hL : d.Hoop s len M A)
    (x y : K.G → S.Flag A) (i : K.G) :
    s.NoOverlap len (d.shell M A) (d.strands h x i) (d.strands h y i) := by
  obtain ⟨_, hf⟩ := hL
  exact hf.noOverlap i (clear_send h _) (clear_send h _)

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
