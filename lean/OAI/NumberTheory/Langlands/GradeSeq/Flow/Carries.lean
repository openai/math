module

public import OAI.NumberTheory.Langlands.GradingRoll
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Flow carrying

Notation that a macro Jensen map carries sample-dependent flags to a flag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSeq.Flow

variable {I : Type} {U : UFrame I} {S : GradeSeq.{0,0} U}
  {C : Batch.{0,0} U} {w v : I → PosReal} (F : S.Flow w v C)

/-- The macro flow carries flags to flag. -/
def Carries (f : C.Path → (S.win w).Flags) (g : (S.win v).Flags) : Prop :=
  (S.win w).Internal f ∧ F.flag ((S.win w).roll C f) = g

variable [CutRepAPI] [U.CI]

theorem carries_zero : F.Carries (fun _ => 0) 0 :=
  ⟨.const _, by rw [CutSeq.roll_zero, F.contraction.map_zero]⟩

theorem carries_vertical : F.Carries (fun _ => S.vertical w) (S.vertical v) :=
  ⟨.const _, by rw [CutSeq.roll_const, F.flag_vertical]⟩

namespace Carries

variable {F}
  {x y : C.Path → (S.win w).Flags} {u z : (S.win v).Flags}

theorem dilate (hx : F.Carries x u) (a : ℝ) :
    F.Carries (fun c => dilate a (x c)) (dilate a u) := by
  refine ⟨hx.1.dilate _, ?_⟩
  rw [CutSeq.roll_dilate _ _ hx.1, F.contraction.map_dilate, hx.2]

theorem mean_pairing_le (hx : F.Carries x u) (hy : F.Carries y z) :
    C.mean (fun c => pairing (x c) (y c)) ≤ pairing u z := by
  rw [← hx.2, ← hy.2, ← CutSeq.pairing_roll _ _ hx.1 hy.1]
  exact F.pairing_le ..

theorem le_pairing (hx : F.Carries x u) (hy : F.Carries y z) {a : ℝ}
    (h : ∀ c, a ≤ pairing (x c) (y c)) :
    a ≤ pairing u z :=
  (C.le_mean (hx.1.pairing hy.1) h).trans (hx.mean_pairing_le hy)

theorem coneAdd_of_le (hx : F.Carries x u) (hy : F.Carries y z)
    (h : ∀ c, pairing u z ≤ pairing (x c) (y c)) :
    F.Carries (fun c => coneAdd (x c) (y c)) (coneAdd u z) := by
  refine ⟨hx.1.coneAdd hy.1, ?_⟩
  rw [CutSeq.roll_coneAdd _ _ hx.1 hy.1, ← hx.2, ← hy.2]
  apply F.contraction.map_coneAdd (F.radius _)
  rw [hx.2, hy.2, CutSeq.pairing_roll _ _ hx.1 hy.1]
  exact le_antisymm (C.le_mean (hx.1.pairing hy.1) h) (hx.mean_pairing_le hy)

theorem coneAdd (hx : F.Carries x u) (hy : F.Carries y z)
    (h : ∀ c, pairing (x c) (y c) = pairing u z) :
    F.Carries (fun c => coneAdd (x c) (y c)) (coneAdd u z) :=
  hx.coneAdd_of_le hy fun c => (h c).ge

variable {s : I → PosReal} {D : WidthDiv U s w}
  (E : WidthDiv U w v) (K : WidthDiv U s v)
include E

theorem le_test (hx : F.Carries x u) (hd : D.Long)
    {p : (S.win s).Flags} {a : ℝ} (h : ∀ c, a ≤ S.test D p (x c)) :
    a ≤ S.test K p u := hx.2 ▸ F.le_test E K hd hx.1 h

end Carries
end OAI.NumberTheory.Langlands.GradeSeq.Flow
