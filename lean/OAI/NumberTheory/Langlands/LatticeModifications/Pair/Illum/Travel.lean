module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shallow
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plunge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Span

/-! # Completing shallow crossing -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable [DayLaw] [Forge.DialLaw] [Bare.Hand]
variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [CastLaw] [ClearFilmLaw]
variable [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

theorem motionLaw (w : ∃ k : Kite.Mill, k.Wide) : MotionLaw where
  entry := by
    intro I _ _ f U r
    obtain ⟨_,w⟩ := w
    have u := w r.new.aboard
    have e := r.placed.scaled
    have e' := r.tgt.scaled
    have o : r.Opens _ :=
      ⟨u.support e e' r.new.exterior,u.firm e e' r.new.exterior⟩
    exact ⟨_, r.steps (easyPool r.old) (easyPool r.new) (r.dip o (fun _ => r.shallow o))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
