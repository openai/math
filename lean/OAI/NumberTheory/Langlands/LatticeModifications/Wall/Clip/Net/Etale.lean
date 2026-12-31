module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Net
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.LocalBasis

/-!
Thickness by affine étale charts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

namespace Net

open Langlands

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {X : Space k}
  {A : CommAlgCat.{0} k} {x : X A} {N : Net X}

private lemma charts (Y : Space k) [IsScheme Y] : FpqcJoint (Chart.ι (X := Y)) :=
  (ZarJoint.of_open Chart.openImm (by simpa only [Chart.range_ptMap] using Chart.cover)).fpqc

/-- A net whose good points are perfect-ring points and preserved by
étale extensions to perfect rings. -/
structure Sticks (N : Net X) : Prop where
  perfect {A : _} {x : X A} : N.good x → PerfectRing A p
  keep {A B : _} (φ : A ⟶ B) {x : X A} :
    N.good x → Etale (Spec.map φ) → PerfectRing B p → N.good (X.map φ x)

lemma Sticks.leading [IsPerfect p X] (h : N.Sticks p) (a : N.Earlier x)
    (ha : Etale (ofPoint a.point)) : Leading a := by
  intro b
  let Y := pb (ofPoint a.point) (ofPoint b.point)
  have e := ha.pb_snd (ofPoint b.point)
  have sY : IsScheme Y := e.representable.scheme
  have pa := h.perfect a.good
  have pb' := h.perfect b.good
  have : IsPerfect p Y := (pb.isPullback ..).isPerfect p
  let y : Y A := ⟨(a.into,b.into), a.eqn.trans b.eqn.symm⟩
  apply (charts Y y).mono
  rintro _ φ ⟨c,ψ,hψ⟩ _ rfl
  let u : a.ring ⟶ c.A := c.x.val.1
  let v : b.ring ⟶ c.A := c.x.val.2
  have ua : u ≫ ψ = a.into ≫ φ := congrArg (fun z => z.val.1) hψ
  have vb : v ≫ ψ = b.into ≫ φ := congrArg (fun z => z.val.2) hψ
  have ev : Etale (Spec.map v) := c.openImm.etale.comp e
  have pc := (isPerfect_spec p c.A).mp (c.openImm.isPerfect p)
  refine ⟨⟨_, _, h.keep v b.good ev pc, ψ, ?_⟩, ⟨u,c.x.property,ua⟩, ⟨v,rfl,vb⟩⟩
  erw [← X.map_comp, vb, X.map_comp, b.eqn]

lemma Sticks.thick [IsPerfect p X] (h : N.Sticks p)
    (charts : ∀ t : X.Pt, ∃ A, ∃ x : X A, N.good x ∧ Etale (ofPoint x) ∧
      t ∈ Set.range (ptMap (ofPoint x))) : N.Thick := by
  choose A x g e r using charts
  have f : FpqcJoint (fun i => ofPoint (x i)) :=
    .of_flat_lfp (fun i => (e i).smooth.flat)
      (fun i => (e i).smooth.locallyFinitePresentation)
      (fun i => ⟨_,r i⟩)
  intro B y
  apply (f y).mono
  rintro _ φ ⟨i,ψ,hψ⟩
  exact ⟨⟨_, _, g i, ψ, hψ⟩, h.leading p _ (e i)⟩

variable [ChartedAPI k]

lemma chart (c : Charted X) (s : X.Pt) :
    ∃ B, ∃ y : X B, Etale (ofPoint y) ∧ PerfectRing B p ∧
      s ∈ Set.range (point y) := by
  obtain ⟨Y,f,a,h⟩ := c.atlas
  obtain ⟨r,rfl⟩ := h s
  have := a.domain.qcSepScheme
  obtain ⟨z,q,rfl⟩ := Chart.cover r
  have := a.domain.charted.isPerfect p
  refine ⟨z.A,f.app z.x,?_,?_,q,(ptMap_point ..).symm⟩
  · rw [← ofPoint_comp]
    exact z.openImm.etale.comp a.etale
  · exact (isPerfect_spec p z.A).mp (z.openImm.isPerfect p)

omit [ChartedAPI k] in
private lemma local_frame (L : QC.Line X) (x : X A) :
    ZLocal A fun φ => Nonempty (L.Frame (X.map φ x)) := by
  intro q
  obtain ⟨s,hs,⟨b⟩⟩ := L.isLine.basis_away x q
  let f : L.Frame (X.map (toAway s) x) :=
    ⟨b.equivFun.trans (LinearEquiv.funUnique _ _ _)⟩
  apply Near.of_away hs
  intro _ ψ
  exact ⟨f.map ψ (X.map_comp ..).symm⟩

variable {ι : Type} [Finite ι]

lemma framed_chart (c : Charted X) (L : ι → QC.Line X) (s : X.Pt) :
    ∃ B, ∃ y : X B, Etale (ofPoint y) ∧ PerfectRing B p ∧
      (∀ i, Nonempty ((L i).Frame y)) ∧ s ∈ Set.range (point y) := by
  obtain ⟨B,y,e,py,q,rfl⟩ := chart p c s
  obtain ⟨r,hr,h⟩ := (ZLocal.all (h := fun i => local_frame (L i) y) q).exists_away
  refine ⟨_, _, ?_, ?_, h, ?_⟩
  · rw [ofPoint_map]
    exact (openImm_toAway r).etale.comp e
  · exact (isPerfect_spec p _).mp ((openImm_toAway r).isPerfect p)
  · obtain ⟨w,rfl⟩ := exists_primeMap_toAway hr
    exact ⟨w,point_map ..⟩

lemma thick_framed (h : N.Sticks p) (c : Charted X) (L : ι → QC.Line X)
    (test : ∀ {B} (y : X B), Etale (ofPoint y) → PerfectRing B p →
      (∀ i, Nonempty ((L i).Frame y)) → N.good y) :
    N.Thick := by
  have := c.isPerfect p
  apply h.thick p
  intro s
  obtain ⟨B,y,e,py,f,w⟩ := framed_chart p c L s
  exact ⟨B,y,test _ e py f,e,by rwa [range_ptMap_ofPoint]⟩

def crystal (p : ℕ) (X : Space k) : Net X where
  good {B} _ := PerfectRing B p

lemma crystal_thick (c : Charted X) : (crystal p X).Thick := by
  refine thick_framed p ⟨fun h => h, fun _ _ _ _ e => e⟩ c Empty.elim ?_
  intro _ _ _ h _
  exact h

end Net
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
