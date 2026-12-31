module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Permit
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.Pure
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Growing season -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open _root_.CategoryTheory Langlands.AG Space Crewed

section dimension

variable {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}

lemma pure_cut (hx : Charted X) (hy : Charted Y)
    {i : Y ⟶ X} (hi : ClosedImm i)
    {L : QC.Line X} {s : L.sheaf.Sec}
    (r : Set.range (ptMap i) = s.zeroSet)
    (d : Dense s.zeroSetᶜ)
    {n} (p : PureDim X (n + 1)) :
    PureDim Y n := by
  rw [s.zeroSet_eq] at r d
  rw [compl_compl] at d
  intro y h
  rw [← hy.dimCl_immersion hx (ChartDimAPI.closed_immersion hi)]
  have e : dimCl (ptMap i y) + 1 = (n + 1 : ℕ) := by
    refine hx.cut_dim d p ⟨r.subset (Set.mem_range_self y), ?_⟩
    intro x hx hxy
    obtain ⟨z, rfl⟩ := r.symm.subset hx
    exact ptMap_mono i (h (hi.pt.isInducing.specializes_iff.mp hxy))
  push_cast at e
  exact ENat.add_left_injective_of_ne_top (by simp) e

lemma pure_above (hx : Charted X) (hy : Charted Y)
    {s : Set Y.Pt} (hs : IsOpen s) {f : X ⟶ Y} (h : IsoAbove f s)
    (d : Dense (ptMap f ⁻¹' s)) {n} (p : PureDim Y n) :
    PureDim X n := by
  let g := (Y.onSet s).ι
  have sq := pb.isPullback f g
  have hg : OpenImm g := openImm_onSet hs
  have ui := hg.base sq.flip
  have : IsIso (pb.snd f g) := h.base_isIso sq (range_ptMap_onSet s).subset
  have dense : DenseRange (ptMap (pb.fst f g)) := by
    rw [DenseRange, sq.range_ptMap]
    simpa [g, range_ptMap_onSet]
  have hu := hx.openImm ui
  have ue : Etale (pb.fst f g) := ui.locally _
  have ve : Etale (pb.snd f g ≫ g) := ((OpenImm.of_isIso _).comp hg).locally _
  have := hx.t0; have := hx.quasiSober
  intro x mx
  obtain ⟨z, hz⟩ := hu.hasDimAtlas.dense_lift dense x
  obtain rfl := ((show Specializes _ _ from hz).antisymm (mx hz)).eq
  rw [hu.dimCl_etale hx ue, ← hu.dimCl_etale hy ve]
  exact p _ ((hu.min_etale hy ve z).mpr ((hu.min_etale hx ue z).mp mx))

lemma dimLE_of_pure (hx : Charted X) {n} (p : PureDim X n) : DimLE X n := by
  have := hx.quasiSober
  simpa [DimLE] using p.dim_le

end dimension

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {X Y : Model O T}
  [ChartDimAPI R.k] [LandAPI S] [CrownAPI S] [ClimateAPI S]

lemma Model.season_of_pure {d}
    (ho : O.Valid) (high : 1 ≤ O.level) (c : X.farm.Climate)
    (p : PQPProper X.map) (pure : PureDim X.space (O.raw + d + 1))
    (tile : X.special.gd.Tiled) : X.Season d := by
  have ps : PureDim X.special.space (O.raw + d) :=
    pure_cut (L := QC.Line.one _) (s := X.farm.param.sec)
      c.charted c.sp c.closed c.range c.dense pure
  have e : S.overhead O.level + (S.dim + d : ℕ) = ((O.raw + d : ℕ) : ℤ) := by
    push_cast
    rw [← add_assoc, O.overhead_eq]
  have ds : DimLE X.special.space (S.overhead O.level + (S.dim + d : ℕ)) :=
    e.symm ▸ dimLE_of_pure c.sp ps
  refine ⟨ho, high, c, c.day ?_ ?_ tile ?_, p, p.base (pb.isPullback ..), pure, ps, ?_, ds⟩
  · exact (LandAPI.fresh X.special.act).toAiry
  · exact LandAPI.flat X.special.act
  · exact CrownAPI.short X.special high c.sp ds
  · rw [e, ← Nat.cast_add_one]
    exact dimLE_of_pure c.charted pure

-- Conditional on climate production, separate role.
lemma seasonAPI_of_climate [PermitAPI S]
    (hc : ∀ ⦃O : Layer S⦄, O.Valid → ∀ ⦃T⦄ ⦃X : Model O T⦄, X.farm.job.Clean → X.farm.Climate) :
    SeasonAPI S where
  refine {O T X Y d} s {a} h := by
    have c := hc s.layer (X := X) h.clean
    apply Model.season_of_pure s.layer s.high c
    · exact a.over ▸ h.proper.comp s.proper
    · refine pure_above c.charted s.climate.charted ?_ h.iso ?_ s.pure
      · exact (QC.Sec.isClosed_zeroSet _ (h := (QC.Line.one _).isLine.isBundle)).isOpen_compl
      · exact a.lift.nz ▸ h.dense
    · have ample : ∃ L : VLine X.farm.job.param, RelAmple a.map L.line.val := by
        change ∃ L : VLine (Job.param ⟨_, X.farm.t⟩), RelAmple a.map L.line.val
        rw [← a.t]
        exact h.ample
      exact (c.cultivate ample s.day.chart s.day.airy s.day.tiled
        s.climate.closed a.special.gdMap a.special.equivariant.actor_cart rfl).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
