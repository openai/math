module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Delta
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Root geometry via cofinal finite points
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open Langlands

open _root_.CategoryTheory Langlands.AG

variable {G : Ground}

open Job Space TopologicalSpace

variable [ChartDimAPI G.k]
variable {k : Type} [Field k] [ChartDimAPI k] {X : Space k}

/-- Near any given point `p`, all points of a closed set have a
generization in the set which also specializes to `p`. -/
lemma fork (hx : Charted X) {s : Set X.Pt} (hs : IsClosed s) (p : X.Pt) :
    ∃ V, IsOpen V ∧ p ∈ V ∧
      ∀ ⦃q⦄, q ∈ s → q ∈ V → ∃ r ∈ s, r ≤ q ∧ r ≤ p := by
  have := hx.noetherian
  have := hx.quasiSober
  obtain ⟨S, hf, hc, hi, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  let T := {A ∈ S | p ∉ A}
  have ft : T.Finite := hf.subset (Set.sep_subset ..)
  have : IsClosed (⋃ A ∈ T, A) := ft.isClosed_biUnion fun A h => hc A h.1
  refine ⟨_, this.isOpen_compl, ?_, ?_⟩
  · intro h
    obtain ⟨A,hA,hp⟩ := Set.mem_iUnion₂.mp h
    exact hA.2 hp
  · rintro q ⟨A,hA,hq⟩ hV
    have hp : p ∈ A := by
      by_contra hn
      exact hV (Set.mem_iUnion₂.mpr ⟨A, ⟨hA,hn⟩, hq⟩)
    obtain ⟨r,hr⟩ := QuasiSober.sober (hi A hA) (hc A hA)
    exact ⟨r, ⟨A,hA,hr.mem⟩, hr.specializes hq, hr.specializes hp⟩


lemma min_mem (hx : Charted X) {s : Set X.Pt} (ho : IsOpen s) (hd : Dense s)
    {p} (hp : IsMin p) : p ∈ s := by
  obtain ⟨V,o,pV,h⟩ := fork hx isClosed_univ p
  obtain ⟨y,yV,ys⟩ := hd.inter_open_nonempty V o ⟨p,pV⟩
  obtain ⟨r,-,ry,rp⟩ := h (Set.mem_univ y) yV
  exact Specializes.mem_open ((hp rp).trans ry) ho ys

lemma minimal_image {Y : Space k} (hx : Charted X) {f : X ⟶ Y}
    (hf : IsOpenMap (ptMap f)) {s : Set Y.Pt} (hs : IsClosed s)
    {p} (hp : Minimal (· ∈ ptMap f ⁻¹' s) p) :
    Minimal (· ∈ s) (ptMap f p) := by
  obtain ⟨V,o,pV,h⟩ := fork hx (hs.preimage (continuous_ptMap f)) p
  refine ⟨hp.1, ?_⟩
  intro q hq qp
  obtain ⟨r,rV,rfl⟩ := Specializes.mem_open qp (hf V o) ⟨p,pV,rfl⟩
  obtain ⟨t,ht,tr,tp⟩ := h hq rV
  exact Specializes.map ((hp.2 ht tp).trans tr) (continuous_ptMap f)

section
variable {X Y : Job G}

omit [ChartDimAPI G.k] in
lemma Job.center_closed (X : Job G) : IsClosed X.param.sec.zeroSet :=
  QC.Sec.isClosed_zeroSet _ (QC.Line.one _).isLine.isBundle

omit [ChartDimAPI G.k] in
lemma Job.open_nz (X : Job G) : IsOpen X.nz := X.center_closed.isOpen_compl

lemma root_map (hx : Charted X.space) {f : X.space ⟶ Y.space}
    (hf : IsOpenMap (ptMap f)) (e : X.nz = ptMap f ⁻¹' Y.nz)
    {p : X.space.Pt} (hp : X.param.RootPoint p) :
    Y.param.RootPoint (ptMap f p) := by
  have ec : X.param.sec.zeroSet = ptMap f ⁻¹' Y.param.sec.zeroSet :=
    compl_injective e
  apply minimal_image hx hf Y.center_closed
  rwa [← ec]

lemma open_shrink (hx : Charted X.space) (p : X.space.Pt) :
    ∃ V, IsOpen V ∧ p ∈ V ∧
      ∀ ⦃q⦄, X.param.RootPoint q → q ∈ V → q ≤ p := by
  obtain ⟨V,o,pV,h⟩ := fork hx X.center_closed p
  refine ⟨V,o,pV,fun q hq qV => ?_⟩
  obtain ⟨r,hr,rq,rp⟩ := h hq.1 qV
  exact (hq.2 hr rq).trans rp

end

lemma pure_of_isoAbove {Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} {s : Set Y.Pt} (hs : IsOpen s) (hi : IsoAbove f s)
    (hd : Dense (ptMap f ⁻¹' s)) {n} (hy' : PureDim Y n) : PureDim X n := by
  let i := (Y.onSet s).ι
  have ei : OpenImm i := openImm_onSet hs
  have ri : Set.range (ptMap i) = s := range_ptMap_onSet s
  have sq := pb.isPullback f i
  have iso := hi.base_isIso sq ri.subset
  have eu := ei.base sq.flip
  have ev := ((OpenImm.of_isIso (pb.snd f i)).comp ei).etale
  have chart := hx.openImm eu
  intro x hx'
  obtain ⟨p,rfl⟩ : x ∈ Set.range (ptMap (pb.fst f i)) := by
    rw [sq.range_ptMap,ri]
    exact min_mem hx (hs.preimage (continuous_ptMap f)) hd hx'
  rw [chart.dimCl_etale hx eu.etale, ← chart.dimCl_etale hy ev]
  exact hy' _ ((chart.min_etale hy ev _).mpr ((chart.min_etale hx eu.etale _).mp hx'))

lemma noble_pure {X : Job G} {Y : X.Lift} (y : Y.Noble) (x : X.Clean)
    {n} (h : PureDim X.space n) : PureDim Y.space n :=
  pure_of_isoAbove y.charted x.charted X.open_nz y.iso (Y.nz ▸ y.dense) h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
