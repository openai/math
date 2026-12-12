module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Hodge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory

/-! # Hodge on Nori systems recovers the archimedean geometric systems on cells -/

public section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell Groups MumfordTate

variable [ArchTheory] {n : Type} [DecidableEq n] [Fintype n]
  {X : Cell (SchFT qbar)} {i : ℤ} {Y : NSys n}

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Frames.hodge_nsys (r : X.Frames qbarMap i n) :
    r.nsys.hodge = r.hsys :=
  RSys.ext rfl (funext r.gl_hodgeGauge)

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Frames.hodge_dual_nsys (r : X.Frames qbarMap i n) :
    NSys.hodge r.nsys.dual = r.hsys.dual :=
  congrArg RSys.dual r.hodge_nsys

lemma IsNoriSys.geometric (h : IsNoriSys Y) : HGeometric Y.hodge := by
  refine h.restrict le_rfl qbarHodgeGauge ?_
  rintro _ _ _ _ ⟨_,_,r,rfl⟩
  change HGeometric r.nsys.hodge
  rw [r.hodge_nsys]
  exact r.hsys_geometric .val

end OAI.NumberTheory.Transcendence.MixedTate
