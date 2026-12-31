module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws

/-!
# Calibration of seed orientation via the thread at standard fiber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {w : List (Step n E)} (σ : Equiv.Perm E) (a : Mosaic w)
  [Grass.API] [ChowBM k] [Biv (Space k)] [Orientation k]
  [TileOrientation p k n E] [ThreadLaws p k n E] [TileOrientationLaws p k n E]
  [MarkProper p k n E] [ProperCancel (Space k)] [Good (pt k)]
  [FlatBasic k] [GrassChowAPI k]

/-- The bounded seed is the push of the oriented fiber at the standard lattice.
The orientation class there corresponds through a perfect equivalence (the
thread) to the fundamental class on an ordinary flag variety. -/
theorem seed_orientation :
    let c := (a.mossOrient p k).eval (ptClass k)
    BProper (a.mossFlag p k σ) ∧
      (a.seed p k σ).eval (ptClass k) = push (a.mossFlag p k σ) c ∧
      ∃ (Y : Space k) (y : Y ⟶ a.rug p k) (t : a.moss p k ⟶ Y),
        IsPullback y Y.toPt (a.loom _) (latSpace.stdHom ..) ∧
        t ≫ y = a.mossTile p k ≫ a.thread p k ∧
        BProper Y.toPt ∧ BFlat Y.toPt a.dim ∧
        PerfectEquiv p t ∧ BProper t ∧ Function.Bijective (push t) ∧
        push t c = fundamental Y := by
  have hf : BProper (a.mossFlag p k σ) := bounded.proper_in (a.seed_proper ..)
  refine ⟨hf, Op.post_eval _ hf bounded.proper.rep _, ?_⟩
  let u := a.mossTile p k ≫ a.thread p k
  have base : u ≫ a.loom _ = toPt _ ≫ latSpace.stdHom .. := by
    rw [← (a.moss_pb p k).w]
    unfold u
    rw [Category.assoc, a.thread_base p k]
  let Y := pb (a.loom (latSpace.red p k n)) (latSpace.stdHom ..)
  let y : Y ⟶ a.rug p k := pb.fst ..
  let t : a.moss p k ⟶ Y := pb.lift u (toPt _) base
  have e : t ≫ y = u := pb.lift_fst ..
  have Q : IsPullback y Y.toPt (a.loom _) (latSpace.stdHom ..) := pb.isPullback ..
  have U : IsPullback (a.mossTile p k) t (a.thread p k) y :=
    .of_bot (by rw [a.thread_base p k]; exact a.moss_pb p k) e.symm Q
  have hp := (a.loom_rug p k).proper.base Q
  obtain ⟨ht,hc⟩ := a.thread_post_base p k (a.moss_pb ..) Q e.symm rfl
  have : Good Y := (a.loom_rug p k).proper.rep Q
  refine ⟨Y, y, t, Q, e, hp, (a.loom_rug p k).flat.base Q,
    (a.thread_perfect p k).base U, ht.proper, (a.thread_bequiv p k).bijective U, ?_⟩
  erw [fundamental, ← hc, Op.post_eval _ ht.proper hp.rep]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
