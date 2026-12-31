module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Peep
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.MixedProof
import OAI.NumberTheory.Langlands.LatticeModifications.Actor
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure

/-!
# Bare EG readout
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open scoped AG.Concrete

theorem lightbox_peep (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    L.Peep p k σ := by
  have := chowField k p
  have := ProjB.cellAPI
  have := AG.Concrete.ratBound p k
  have m : Branch (uBranch.pieceProject p k σ w L.a L.t L.l) := MarkerAPI.piece_branch L.range
  have r := m.bproper.rep
  have s : Silken p (L.peepFar p k σ) L.peepDepth := by
    unfold SlotLevel.peepFar
    rw [← returnLeg.drop_snd]
    exact ((isoJet.silk ..).base (returnLeg.isPullback_drop ..)).comp
      ((chain.silk ..).base (pb.isPullback ..))
  have o : (L.peepOrient p k σ).Strong (-(L.peepDepth : ℤ)) := by
    simp only [SlotLevel.peepDepth, Nat.cast_add, neg_add_rev]
    exact returnLeg.strong_orient ..
  have g : Framed (L.peepSite p k σ) L.peepDepth := by
    refine ⟨r.comp o.rep, ?_, fun l => ⟨max l L.s, le_max_left .., ⟨?_⟩⟩⟩
    · simpa using RelBound.precomp o.rep o.rel (m.rel_zero r)
    · exact uBranch.pieceAction p k σ L.range
        (L.room.mono le_rfl (by exact_mod_cast le_max_right ..))
  have u : Op.GradedIso (L.peep p k σ) (wordDim w + -(L.peepDepth : ℤ)) :=
    (o.gradedIso r rfl).comp (bounded.pd_gradedIso L.range) (fun _ => rfl)
  intro D N hN t ht
  obtain ⟨hg,h⟩ := g.reading D hN ht
  have test : SmoothModel p D.S (D.d + D.j) :=
    (D.cell.bsmooth.smoothModel (D.smooth.smoothModel p D.pure)).perfection
  have sm := s (pb.isPullback _ t) test
  refine ⟨sm, sm.good, hg, ?_⟩
  intro _ _ _ b d
  constructor
  · simpa only [Op.base_eval,sub_neg_eq_add] using d.strong (o.base (pb.isPullback _ t))
  intro j hj
  let i := j - wordDim w + (wordDim w + -(L.peepDepth : ℤ))
  rw [show D.m + L.peepDepth - j = D.m - i by dsimp [i]; ring]
  apply (h d i (by dsimp [i]; omega)).comp (f := L.peep p k σ)
  refine ⟨fun x hx => (u.degree x _).mpr hx,u.bijective.1.injOn,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := u.bijective.2 y
  exact ⟨x,(u.degree x _).mp hy,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
