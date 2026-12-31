module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Criterion after refinement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig

open _root_.CategoryTheory AG Space GD Clasp Filter PressureRoots

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  [ChartDimAPI R.k] [TileAPI R.k] [CourtyardAPI R.k] [ScreenAPI R]
  (g : A.Armed)
  {X : A.Rig} {L : EPicR X.farm.special.gd} {s : Set X.farm.special.space.Pt}
include g

private theorem Catches.slot (p : X.Catches s L) (B : Set R.I) :
    ∀ᶠ Y in atTop, ∀ (a : X.Arrow Y) y, ptMap a.transplant.sp y ∈ s → BasicAt Y y B →
      EPicR.pull a.transplant.map L ∈ Y.farm.special.gd.weakAt y := by
  obtain ⟨c,h,cy,f,k⟩ := p.2 B
  obtain ⟨I,hi,v,t⟩ := f.captures X.screen X.nice.layer
  obtain ⟨Z,hz,_⟩ := g.above_screen (U := I) v 0
  filter_upwards [eventually_ge_atTop Z] with Y hy a y ps b
  obtain ⟨r⟩ := hz.trans (screen_le hy)
  obtain ⟨u⟩ := t Y.screen _ a.map.layer r.reads a.reads
  have d := g.policy.day Y
  have e : Y.farm.special.gd.Floor := ⟨d.chart,d.airy,d.tiled,d.flat⟩
  refine Crystal.weak_of_lit e.base e.tiled ?_ ?_ ?_ (f.range_nest b)
    (p.1.map (EPic.pull _)) (fun _ eq => u.lit h k (eq ▸ b) (eq ▸ ps))
  · exact (c.nest Y _).equivariant.actor_cart
  · exact f.branch.pb_snd _
  · exact cy.pb d.chart (S.atlas_pqp c.l).charted _ _

theorem Catches.bakes (p : X.Catches s L) :
    ∀ᶠ Y in atTop, ∀ (a : X.Arrow Y) y, ptMap a.transplant.sp y ∈ s →
      EPicR.pull a.transplant.map L ∈ Y.farm.special.gd.weakAt y := by
  filter_upwards [eventually_all.mpr (p.slot g)] with Y h a y py
  obtain ⟨B,hb⟩ := exists_basic y
  exact h B a y py hb

theorem Catches.openWall (p : X.Catches s L)
    {d} (zone : X.zone d ⊆ s) :
    OpenWall X d L := by
  have : Nonempty A.Rig := ⟨X⟩
  have : IsDirectedOrder A.Rig := ⟨g.upper⟩
  obtain ⟨Y,k,⟨a⟩⟩ := ((p.bakes g).and (eventually_ge_atTop X)).exists
  exact .pull a (.seen <| tested_iff.mpr fun y hy => k a y (zone (zone_pull a hy)))

theorem Catches.admissible (p : X.Catches Set.univ L) : Admissible X L :=
  p.openWall g (Set.subset_univ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall

open LinearAlgebra.Langlands

open Wall Ordnance AG GD

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  (g : A.Armed)
  {X : A.Rig} {d : VDivR X.farm.param} {L : EPicR X.farm.special.gd}

lemma weak (h : L ∈ X.farm.special.gd.weak) :
    OpenWall X d L := .seen fun t _ => Farm.mild_of_weak h t

lemma smul (h : OpenWall X d L) {r : ℝ} (hr : 0 ≤ r) : OpenWall X d (r • L) := by
  induction h with
  | seen h => exact .seen fun t p x hx => PointedCone.smul_mem _ hr (h t p x hx)
  | pull a _ ih => exact .pull a (by rwa [map_smul])
  | approx M hw _ ih =>
    exact .approx _ (PointedCone.smul_mem _ hr hw)
      (fun ε he => by rw [smul_comm ε r, ← smul_add]; exact ih _ he)

include g

lemma lift (h : OpenWall X d L) {Y} (a : X.Arrow Y) :
    OpenWall Y (a.transplant.fee d) (EPicR.pull a.transplant.map L) := by
  induction h generalizing Y with
  | seen h => exact .seen (Rig.tested.pull h a)
  | approx M hw _ ih =>
    refine .approx (EPicR.pull a.transplant.map M) (weak_pull a.transplant.map hw) (fun ε he => ?_)
    simpa only [map_add,map_smul] using ih ε he a
  | @pull X Z d L b _ ih =>
    obtain ⟨T,⟨q⟩,⟨r⟩⟩ := g.upper Y Z
    apply OpenWall.pull q
    specialize ih r
    rw [← EPicR.pull_comp] at ih ⊢
    have e := g.policy.uniq (a.trans q).move (b.trans r).move
    rw [Rig.Arrow.transplant_trans, Rig.Arrow.transplant_trans] at e
    exact (congrArg (fun v : X.farm.Transplant T.farm =>
      OpenWall T (v.fee d) (EPicR.pull v.map L)) e).mpr ih

omit g in
private lemma add_seen (h : OpenWall X d L)
    {J} (k : X.tested d J) : OpenWall X d (L + J) := by
  induction h with
  | seen h => exact .seen fun t p x hx => add_mem (h t p x hx) (k t p x hx)
  | pull a _ ih => exact .pull a (by rw [map_add]; exact ih (k.pull a))
  | approx M hw _ ih =>
    exact .approx M hw (fun ε he => by rw [add_right_comm]; exact ih ε he k)

lemma add (h : OpenWall X d L)
    {J} (k : OpenWall X d J) : OpenWall X d (L + J) := by
  induction h with
  | seen h => rw [add_comm]; exact k.add_seen h
  | pull a _ ih => exact .pull a (by rw [map_add]; exact ih (k.lift g a))
  | approx M hw _ ih =>
    exact .approx M hw (fun ε he => by rw [add_right_comm]; exact ih ε he k)

lemma dual :
    OpenWall X d L ↔ ∀ f : EPicR X.farm.special.gd →ₗ[ℝ] ℝ,
      (∀ y, OpenWall X d y → 0 ≤ f y) → 0 ≤ f L := by
  let cone : PointedCone ℝ (EPicR X.farm.special.gd) := {
    carrier := {L | OpenWall X d L}
    zero_mem' := weak (zero_mem _)
    add_mem' := fun h k => add g h k
    smul_mem' := by rintro ⟨_,hp⟩ _ h; exact smul h hp }
  have i : X.farm.special.gd.weak ≤ cone := fun _ p => weak p
  refine ⟨fun h _ f => f _ h, fun h => ?_⟩
  obtain ⟨w,v⟩ := S.hasWidth
  obtain ⟨b,_,p⟩ := g.access X
  obtain ⟨_,_,e⟩ := p v
  refine .approx _ (PointedCone.mem_of_mem_algInterior e) (fun ε hε => ?_)
  rw [add_comm]
  exact PointedCone.mem_of_mem_algInterior <|
    PointedCone.add_dualDual_mem_algInterior
      (cone.algInterior.smul_mem hε (PointedCone.algInterior_mono i e)) h

lemma isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : E →ₗ[ℝ] EPicR X.farm.special.gd) :
    IsClosed {x | OpenWall X d (j x)} := by
  conv => arg 1; arg 1; ext; rw [dual g]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const (f.comp j).continuous_of_finiteDimensional

lemma local_psc (h : X.localPSC d L) : OpenWall X d L := by
  have : Nonempty A.Rig := ⟨X⟩
  have : IsDirectedOrder A.Rig := ⟨g.upper⟩
  refine (dual g).mpr fun f k => h f fun y hy => k y ?_
  obtain ⟨Y,⟨a⟩,h⟩ := ((Filter.eventually_ge_atTop X).and hy).exists
  exact .pull a (.seen (h a))

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall
