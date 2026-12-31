module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! The plumb draw meets the shade in an isolated point by wing narrowing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape _root_.CategoryTheory Axle

variable {R : Roster}

lemma Axle.spot_app {X Y : Space R.k} (f : X ⟶ Y) (x : X R.home) :
    spot (f.app x) = ptMap f (spot x) := by
  unfold spot
  rw [← bpt_comp, Category.assoc, ofPoint_comp]

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]

variable {S : Shape R}

lemma Badge.plumb_narrow (b c : Badge S R.home) {l : ℕ} [NeZero l]
    {X : Space R.k} {f : X ⟶ S.atlas l} (hX : Charted X)
    (d : DimLE X (S.overhead l))
    (inc : c.shade l ⊆ Set.range (ptMap f)) :
    ∃ s, IsOpen s ∧ spot (Axle.zero S) ∈ s ∧ ∀ v ∈ s,
      ptMap (b.plumb ≫ S.forget le_top) v ∈ c.shade l → v = spot (Axle.zero S) := by
  have dim : ∀ v ∈ c.shade l, dimCl v ≤ Fintype.card (S.Wing l) := by
    intro v hv
    obtain ⟨y,rfl⟩ := inc hv
    refine (hX.dimCl_map_le flightPQP.charted f y).trans ?_
    rw [overhead_eq] at d
    exact WithBot.coe_le_coe.mp ((dimCl_le_dim y).trans d)
  obtain ⟨s,hs,h0,hn⟩ :=
    wing_narrow (c := c.shade l) flightPQP.charted (S.atlasAct l).equivariant_id
      (b.low l) _ (ptMap_id _) (GD.isClosed_hull ..) (GD.stable_hull _ _) dim
  rw [Category.id_comp] at hn
  let x := b.low l
  rw [show b.plumb ≫ S.forget le_top = riser x from hom_ext fun _ z => b.plumb_low z l]
  have z : ptMap (riser x) (spot (Axle.zero S)) = spot x := by
    rw [← spot_app]; exact congrArg _ (riser_zero x)
  refine ⟨_,hs.preimage (continuous_ptMap (riser x)), ?_, ?_⟩
  · rwa [Set.mem_preimage, z]
  intro v hv inc
  have q : riser x ≫ rung x = 𝟙 _ := hom_ext fun _ _ => riser_rung ..
  suffices e : ptMap (riser x) v = spot x by
    have t := congrArg (ptMap (rung x)) (e.trans z.symm)
    simpa only [← ptMap_comp,q,ptMap_id] using t
  apply hn _ hv inc
  change ptMap (wing x) _ = ptMap (wing x) (spot x)
  rw [← z]
  simp only [← ptMap_comp,(riser_fiber _).w]
  rw [ptMap_comp,ptMap_comp]
  exact congrArg _ ((terminal_pt _).trans (terminal_pt _).symm)

variable [OrbitLaw S]

theorem provePlumbAxleLaw : PlumbAxleLaw S where
  isolated b := by
    obtain ⟨m,h⟩ := OrbitLaw.eventual b
    let l := m+1
    have hl : m ≤ l := Nat.le_succ m
    obtain ⟨X,f,hX,d,c,w,x,hx⟩ := h l hl
    have inc : b.shade l ⊆ Set.range (ptMap f) :=
      GD.hull_min (Set.singleton_subset_iff.mpr ⟨spot x, by rw [← spot_app,hx]⟩) c.pt.isClosed_range w
    exact ⟨l,b.plumb_narrow _ hX d inc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
