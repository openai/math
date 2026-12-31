module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rainfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
Small stable sets admit badges.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Tidy] [S.River]

variable [S.Hall] [OrbitLow R.p R.k R.n R.E] [SceneAPI R.k]
variable {t : ℕ} [NeZero t]

variable [ClosedMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]

lemma beacon {v : Set (S.atlas t).Pt} (hv : IsClosed v) (sv : (S.gd t).Stable v)
    (d : bound v (S.overhead t + 1))
    {A : R.Alg} [PerfectRing A R.p] (hA : VClosed A)
    (y : S.atlas ⊤ A) (hy : ∀ P, point ((S.forget le_top).app y) P ∈ v) :
    ∃ b : Badge S A, b.data = y := by
  obtain ⟨a,ha⟩ := S.visibility
  have := hA.domain
  refine Exists.imp (fun b h => h.1) (S.visible_badge hA ha y fun i => ?_)
  obtain ⟨m,L,g,r⟩ := (S.wellVisited_eventually.and ((eventually_ge_atTop t).and
    (eventually_ge_atTop (MarkRange.start (S.profile i).word a)))).exists
  obtain ⟨l,h⟩ : ∃ l : ℕ, S.Fits m l :=
    ⟨m + S.buffer, by exact_mod_cast (NeZero.pos t).trans_le g, by simp [throttle]⟩
  rw [S.basic_path ha h i (by exact_mod_cast r)]
  have ht : (t : ℕ∞) ≤ m := by exact_mod_cast g
  have := Showroom.scene (S.atlas_pqp l)
  let p := S.run h ≫ S.slot m i
  have sub : ptMap (S.forget (ht.trans h.le)) ⁻¹' v ⊆
      ptMap p ⁻¹' uAtlas.basic _ _ _ _ _ := by
    refine of_trace_sub (AG.Scene.of_closed (hv.preimage (continuous_ptMap _)))
      (AG.Scene.of_closed (IsClosed.preimage (continuous_ptMap _) ?_)) ?_
    · rw [(ha i).basic_eq (MarkRange.start_iff.mpr (by exact_mod_cast r))]
      exact (MarkerAPI.piece_branch (MarkRange.start_iff.mpr (by exact_mod_cast r))).finiteMap.universallyClosed.isClosedMap.isClosed_range
    · intro x hx
      rw [Set.mem_preimage,Set.mem_preimage,ptMap_ratPt]
      exact S.rain_gap hv sv d L ht h x hx i
  refine sub ?_
  rw [Set.mem_preimage, ptMap_point, forget_forget]
  exact hy _

end Shape

lemma bound.range_closed {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}
    (hx : Charted X) (hy : Charted Y) {n : ℤ} (hd : DimLE X n) {f : X ⟶ Y}
    (hf : ClosedImm f) :
    IsClosed (Set.range (ptMap f)) ∧ bound (Set.range (ptMap f)) n := by
  refine ⟨hf.finiteMap.universallyClosed.isClosedMap.isClosed_range, ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [iDim_eq_of_dimCl (hx.dimCl_immersion hy (ChartDimAPI.closed_immersion hf) x)]
  exact hd.iDim_le x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
