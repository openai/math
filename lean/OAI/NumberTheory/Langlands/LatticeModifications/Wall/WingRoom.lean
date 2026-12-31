module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TransverseAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! Dimension drop in the centered wing fiber. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

class MeadowQP (G : Ground) : Prop where
  pqp (ι : Type) [Finite ι] : PerfectQP (G.meadow ι)

lemma terminal_pt {k : Type} [Field k] (x : (pt k).Pt) : x = basePt k := by
  cases x with
  | point A _ q =>
    exact (point_map (fromBase A) (X := pt k) () q).trans
      (congrArg _ (show (primeMap (fromBase A) q : PrimeSpectrum k) = _ from
        Subsingleton.elim ..))

namespace Shape

open Langlands

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]

lemma riser_tr [WingIsolation R] (x : S.atlas l (baseAlg R.k)) :
    Transverse (riser x) (R.meadowZero _) := by
  obtain ⟨y,rfl⟩ := show ∃ y, x = jet l y from
    ⟨_, (Increment.turn_decode x).symm⟩
  have hf : R.meadowZero _ ≫ riser (jet l y) = dais y l :=
    kpointFoot _ _ (riser_zero _)
  refine transverse_of_wing _ hf ?_ isOpen_univ trivial ?_
  · have e : riser (jet l y) ≫ rung (jet l y) = 𝟙 _ := hom_ext fun _ _ => riser_rung ..
    refine ⟨_,isOpen_univ,trivial,fun v _ h => ?_⟩
    apply_fun ptMap (rung (jet l y)) at h
    simpa only [← ptMap_comp,e,ptMap_id] using h
  · intro v _ _ _ _
    simp only [← ptMap_comp, (riser_fiber (jet l y)).w]
    rw [ptMap_comp,ptMap_comp]
    exact congrArg _ ((terminal_pt _).trans (terminal_pt _).symm)

variable [MeadowQP R.toGround]

lemma flightPQP [ChartedAPI R.k] : PerfectQP (S.atlas l) :=
  (MeadowQP.pqp _).openImm reed_open.2

variable [ChartDimAPI R.k] [WingIsolation R] [RoomLaw R]

theorem wing_room (x : S.atlas l (baseAlg R.k)) :
    ∃ s, IsOpen s ∧ bpt (R.meadowZero _ ≫ riser x) ∈ s ∧
      ∀ {n : ℕ∞} {Y : Space R.k}
        (_ : Charted Y) (Q : Reframe.Raw S n Y)
        {u : Y ⟶ S.atlas l}, Q.Equivariant (S.atlasAct l) u →
        ∀ y : Y.Pt, ptMap u y ∈ s →
        ptMap (wing x) (ptMap u y) = bpt (R.meadowZero _) →
        ∃ a : Q.gd.arr.Pt, ptMap Q.gd.src a = y ∧
          dimCl y + Fintype.card (S.Wing l) ≤ dimCl (ptMap Q.gd.tgt a) := by
  have ht := (MeadowQP.pqp (G := R.toGround) S.Rung).charted
  obtain ⟨t,ot,it,h⟩ :=
    RoomLaw.earn flightPQP.charted ht _ (riser_tr x)
  have e : riser x ≫ rung x = 𝟙 _ := hom_ext fun _ _ => riser_rung ..
  refine ⟨_,ot.preimage (continuous_ptMap (rung x)),?_,?_⟩
  · rw [Set.mem_preimage, ← bpt_comp, Category.assoc, e, Category.comp_id]
    exact it
  · intro n Y hy Q u hu y ht' ey
    obtain ⟨b,hb,_⟩ := (riser_fiber x).exists_pt _ _ ey
    have p := pb.isPullback u (riser x)
    obtain ⟨w,rfl,rfl⟩ := p.exists_pt y b hb.symm
    rw [Set.mem_preimage, ← hb, ← ptMap_comp, e, ptMap_id] at ht'
    obtain ⟨a,ea,d⟩ := h hy Q hu p w ht'
    have hw := hy.pullback ht flightPQP.charted p
    exact ⟨a,ea,(add_le_add_left (hw.dimCl_map_le hy _ w) _).trans d⟩

end Shape

open TopologicalSpace Shape

lemma isolate_closed {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    {c : Set X} (hc : IsClosed c) (x : X)
    (hx : ∀ y ∈ c, y ⤳ x → IsClosed ({y} : Set X)) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ∀ z ∈ s, z ∈ c → z = x := by
  obtain ⟨C,hC,h,i,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let D := {t ∈ C | x ∉ t}
  have d : D.Finite := hC.subset fun _ p => p.1
  refine ⟨_, (d.isClosed_biUnion (f := id) fun t p => h t p.1).isOpen_compl,
    ?_, ?_⟩
  · intro e
    obtain ⟨t,p,e⟩ := Set.mem_iUnion₂.mp e
    exact p.2 e
  rintro z hz ⟨t,ht,hzt⟩
  have hxt : x ∈ t := by
    by_contra e
    exact hz (Set.mem_biUnion (show t ∈ D from ⟨ht,e⟩) hzt)
  have g := (i t ht).isGenericPoint_genericPoint (h t ht)
  have cy := hx _ ⟨t,ht,g.mem⟩ (g.specializes hxt)
  exact (Set.mem_singleton_iff.mp (cy.closure_subset (g.symm ▸ hzt))).trans
    (Set.mem_singleton_iff.mp (cy.closure_subset (g.symm ▸ hxt))).symm


variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
variable [ChartDimAPI R.k] [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]

lemma wing_narrow {n : ℕ∞} {Y : Space R.k} (hy : Charted Y)
    {Q : Reframe.Raw S n Y} {u : Y ⟶ S.atlas l} (hu : Q.Equivariant (S.atlasAct l) u)
    (x : S.atlas l (baseAlg R.k)) (y : Y.Pt)
    (hx : ptMap u y = bpt ((ptIso _).hom ≫ ofPoint x))
    {c : Set Y.Pt} (hc : IsClosed c) (stable : Q.gd.Stable c)
    (dim : ∀ v ∈ c, dimCl v ≤ Fintype.card (S.Wing l)) :
    ∃ s, IsOpen s ∧ y ∈ s ∧
      ∀ v ∈ s, v ∈ c → ptMap (u ≫ wing x) v = ptMap (u ≫ wing x) y → v = y := by
  have hr : (ptIso _).hom ≫ ofPoint x = R.meadowZero _ ≫ riser x := by
    obtain ⟨a,rfl⟩ := show ∃ a, x = jet l a from
      ⟨_, (Increment.turn_decode x).symm⟩
    exact (kpointFoot a _ (riser_zero _)).symm
  rw [hr] at hx
  have hw : ptMap (u ≫ wing x) y = bpt (R.meadowZero _) := by
    rw [ptMap_comp,hx, ← bpt_comp,Category.assoc,(riser_fiber x).w]
    rfl
  have hp := (PerfectQP.pt R.p (k := R.k)).charted
  have mt := (MeadowQP.pqp (G := R.toGround) (S.Wing l)).charted
  have := mt.t0
  have hd : dimCl (basePt R.k) = 0 := dimCl_eq_zero.mpr fun a _ => by rw [terminal_pt a]
  have cl : IsClosed ({ptMap (u ≫ wing x) y} : Set _) := by
    rw [hw, ← isMax_iff_closed, ← dimCl_eq_zero]
    exact nonpos_iff_eq_zero.mp ((hp.dimCl_map_le mt _ _).trans hd.le)
  obtain ⟨t,ot,it,ht⟩ := wing_room x
  have := hy.t0
  have := hy.noetherian
  have := hy.quasiSober
  have cg := hc.inter (cl.preimage (continuous_ptMap (u ≫ wing x)))
  refine (isolate_closed cg y ?_).imp (fun s ⟨os,iy,hs⟩ =>
    ⟨os,iy,fun v hvs hvc e => hs v hvs ⟨hvc,e⟩⟩)
  rintro v ⟨vc,e⟩ gen
  have vt : ptMap u v ∈ t := (gen.map (continuous_ptMap u)).mem_open ot (hx.symm ▸ it)
  obtain ⟨a,rfl,d⟩ := ht hy Q hu v vt (by rw [← ptMap_comp, ← hw]; exact e)
  have le := d.trans (dim _ ((stable _).mp vc))
  rw [← isMax_iff_closed, ← dimCl_eq_zero]
  refine nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right (ENat.natCast_ne_top
    (Fintype.card (S.Wing l)))).mp ?_)
  rwa [zero_add]

/-- Isolated wing cut on any locally isolated chart of a narrow stable set. -/
lemma wing_isolated {n : ℕ∞} {Y Z : Space R.k} (hy : Charted Y)
    {Q : Reframe.Raw S n Y} {u : Y ⟶ S.atlas l} (hu : Q.Equivariant (S.atlasAct l) u)
    {c : Set Y.Pt} (hc : IsClosed c) (stable : Q.gd.Stable c)
    (dim : ∀ v ∈ c, dimCl v ≤ Fintype.card (S.Wing l))
    {i : Z ⟶ Y} (inc : Set.range (ptMap i) ⊆ c) (z : Z (baseAlg R.k))
    (hi : IsolatedAt i ((ptIso _).hom ≫ ofPoint z)) :
    IsolatedAt (i ≫ u ≫ wing ((i ≫ u).app z)) ((ptIso _).hom ≫ ofPoint z) := by
  let p := (ptIso _).hom ≫ ofPoint z
  have h : ptMap u (ptMap i (bpt p)) = bpt ((ptIso _).hom ≫ ofPoint ((i ≫ u).app z)) := by
    rw [← ptMap_comp, ← bpt_comp]
    exact congrArg _ (hom_ext fun _ _ => (i ≫ u).naturality ..)
  obtain ⟨s,os,is,hs⟩ := wing_narrow hy hu _ _ h hc stable dim
  obtain ⟨t,ot,it,ht⟩ := hi
  refine ⟨_,ot.inter (os.preimage (continuous_ptMap i)),⟨it,is⟩,?_⟩
  rintro v ⟨vt,vs⟩ e
  rw [ptMap_comp,ptMap_comp (f := i)] at e
  exact ht v vt (hs _ vs (inc ⟨_,rfl⟩) e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
