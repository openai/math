module

public import OAI.NumberTheory.Langlands.CometGyre
public import OAI.NumberTheory.Langlands.AG.Pennon.Nimbus
public import OAI.NumberTheory.Langlands.AG.ChowDescent
import OAI.NumberTheory.Langlands.AG.Pennon.Push
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-! # Exceptional projective bundle and gyre excess

We verify the kernel-excess criteria. In particular, we identify
the inverse image of the tile in the gyre with the perfected projective
bundle of lowering operators. Both have a reading (to the space
of candidate directions); the defining conditions over the tile match.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open QC Pennon

variable [Grass.API] (c : S.Center)

private abbrev column := (Pennon c.ridge).perfection R.p

private abbrev castLine : Pennon c.ridge ⟶ c.a.bearings R.p R.k :=
  Pennon.push (M := c.ridge) (c.a.plumbs R.p R.k) ≫ c.a.window R.p R.k

private abbrev raw : c.column ⟶ c.a.bearings R.p R.k :=
  perfection.proj R.p _ ≫ c.castLine

private abbrev sighting : c.comE ⟶ c.a.bearings R.p R.k :=
  c.comj ≫ c.a.headingOut R.p R.k

private lemma raw_sound (x : c.column.Pt) :
    ptMap c.raw x ∈ c.a.sound R.p R.k := by
  rw [raw, ptMap_comp]
  obtain ⟨_, _, _, _, _, _, y, e⟩ := pointAlgPerfect R.p (ptMap (perfection.proj R.p _) x)
  rw [← e, ptMap_point, c.a.fits_sound]
  constructor
  · rw [(c.a.hits_iff_heading (c.castLine.app y).1).mp y.1.2]
    exact Submodule.zero_mem _
  · exact fun _ t ht => (c.a.low_iff_plumb y.1 t).mpr
      (inside_push (M := c.ridge) (c.a.plumbs R.p R.k) y ⟨t,ht⟩)

private lemma forward : ∃ f, f ≫ c.raw = c.sighting := by
  have := c.comE_local
  have := c.a.gyre_zariski R.p R.k
  have : IsPerfect R.p c.comE := PerfectLocal.isPerfect R.p
  obtain ⟨u, e, -⟩ := (c.a.window_pb R.p R.k).exists_lift c.sighting c.comp_tile
    ((Category.assoc ..).trans c.comsq.w)
  have t (x) : ptMap u x ∈ (c.a.temper R.p R.k).set :=
    c.a.tempered_of_sound _ _ (by
      rw [← ptMap_comp, e, sighting, ptMap_comp]
      exact c.a.gyre_sound _ _ _)
  obtain ⟨v, q⟩ := lift_inside (M := c.ridge) (c.a.plumbs R.p R.k) u
    (fun _ => (c.a.temper R.p R.k).detect u (PerfectLocal.reduced R.p) t)
  exact ⟨perfection.homLift R.p v, by rw [raw, perfection.homLift_proj_assoc, castLine,
    ← Category.assoc, q, e]⟩

private lemma backward : ∃ g, g ≫ c.sighting = c.raw := by
  have m : c.ridge.IsBundle := (c.a.frill_rank ..).isBundle
  have := Pennon.perfectLocal R.p m
  have := Pennon.zariski m
  obtain ⟨u, e⟩ := c.a.gyre_lift _ c.raw_sound
  obtain ⟨v, q, -⟩ := c.comsq.exists_lift u (perfection.proj R.p _ ≫ π c.ridge)
    (by rw [comf, Mosaic.passage, ← Category.assoc, e]; rfl)
  exact ⟨v, by rw [sighting, ← Category.assoc, q, e]⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma iso_forward : ∃ f, IsIso f ∧ f ≫ c.raw = c.sighting := by
  obtain ⟨f, h⟩ := c.forward
  obtain ⟨g, e⟩ := c.backward
  refine ⟨f, ⟨g, ?_, ?_⟩, h⟩
  · have := c.comE_local
    have := c.a.gyre_zariski R.p R.k
    have : IsPerfect R.p c.comE := PerfectLocal.isPerfect R.p
    have : Mono c.comj := c.comsq.mono_fst_of_mono
    apply (cancel_mono c.comj).mp
    apply (cancel_mono (c.a.needle R.p R.k)).mp
    apply perfection.hom_ext
    simp only [Category.assoc, Category.id_comp]
    change f ≫ g ≫ c.sighting = c.sighting
    rw [e, h]
  · apply perfection.hom_ext
    apply (cancel_mono c.castLine).mp
    simp only [Category.assoc, Category.id_comp]
    change g ≫ f ≫ c.raw = c.raw
    rw [h, e]

/-- Projective-bundle identification and line compatibility. -/
lemma exceptional_projective :
    ∃ f : c.comE ⟶ (Pennon c.ridge).perfection R.p, IsIso f ∧
      (f ≫ perfection.proj R.p _) ≫ π c.ridge = c.comp_tile ∧
      Nonempty (((flag c.ridge).pull (f ≫ perfection.proj R.p _)).sheaf ≅
        (c.comd.L.dual.pull c.comj).sheaf) := by
  obtain ⟨f, hf, e⟩ := c.iso_forward
  rw [raw, ← Category.assoc] at e
  refine ⟨f, hf, ?_, ?_⟩
  · apply (cancel_mono c.incision).mp
    rw [← c.comsq.w]
    exact congrArg (· ≫ c.a.overChart R.p R.k) e
  · have changeLine : sheet c.ridge ≅
        (QC.pull c.castLine).obj (sheet (c.a.sextant R.p R.k)) :=
      let i := asIso (classifies (flag c.ridge) (push_incl (M := c.ridge) (c.a.plumbs R.p R.k)))
      i
    refine ⟨((QC.pull _).mapIso changeLine) ≪≫ ?_⟩
    change (QC.pull ((f ≫ perfection.proj R.p _) ≫ c.castLine)).obj
      (sheet (c.a.sextant R.p R.k)) ≅ (c.comd.L.dual.pull c.comj).sheaf
    rw [e]
    exact (QC.pull c.comj).mapIso (bidualIso (c.a.gyreSail R.p R.k).bund)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChernAPI R.k] [FlatAPI R.k] [ProjChowAPI R.k] [AmpleAPI]
  [ChartedAPI R.k] [ChowModelAPI R.k] [DescentAPI R.k]

theorem gyreKernel : c.HasGyre where
  proper := c.comf_proper
  glue := DescentAPI.glue ⟨c.comf_proper, (c.a.tile_closed ..).bproper, inferInstance,
    c.a.gyre_cover R.p R.k, c.a.gyre_overlaps R.p R.k⟩ c.comsq
  normal := by
    obtain ⟨f, _, h, ⟨i⟩⟩ := c.exceptional_projective
    exact normal _ (c.a.frill_rank ..) c.pos _ _ f h i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
