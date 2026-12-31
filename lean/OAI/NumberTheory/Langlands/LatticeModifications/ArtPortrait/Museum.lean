module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Scene.Canvas
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! The quotient is proper in perfection. Local check via the core charts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

section

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

lemma checkHouse [ChartedAPI k] [TargetLocal (k := k) Separated] [Zariski X]
    (h : PerfectQP Y) (d : UniversallyClosed Y.toPt)
    (l : ∀ y : Y.Pt, ∃ (U : Space k) (i : U ⟶ Y), OpenImm i ∧ y ∈ Set.range (ptMap i) ∧
      PQPProper (pb.snd f i)) :
    House X := by
  have := h.qcSepScheme
  choose U i o s p using l
  have c : ZarJoint i := ZarJoint.of_open o fun y => ⟨y, s y⟩
  have t y : PerfectQP (U y) := h.openImm (o y)
  have w y := (p y).rep.domain (t y)
  have r : RelZariski f := relZariski _
  have a : UniversallyClosed f :=
    TargetLocal.of_joint UniversallyClosed r c fun y => (p y).universallyClosed
  have b : Separated f :=
    TargetLocal.of_joint Separated r c fun y => (p y).separated
  have : ∀ y, QcSepScheme (U y) := fun y => (t y).qcSepScheme
  have : ∀ y, QcSepScheme (pb f (i y)) := fun y => (w y).qcSepScheme
  refine ⟨QcSepScheme.of_base
    (TargetLocal.of_joint Representable r c fun y => representable _)
    (TargetLocal.of_joint QuasiCompact r c fun y => quasiCompact _) b,
    a.comp d, fun x => ?_⟩
  obtain ⟨y,e⟩ := (c.base fun y => (pb.isPullback f (i y)).flip).pt x
  exact ⟨_,_, (o y).pb_fst f, e, w y⟩

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

/-- Side obligations on pole bases. -/
structure Gallery (S : Shape R) : Prop where
  loci (a : ℕ) : PerfectQP (S.cores a)
  closed (a : ℕ) : UniversallyClosed (S.cores a).toPt

namespace Scene

private lemma chart_lift {k : Type} [CommRing k] {X Y : Space k} [IsScheme Y]
    {f : X ⟶ Y} (h : ZarSurj f) (y : Y.Pt) :
    ∃ (B : CommAlgCat.{0} k) (x : X B), OpenImm (ofPoint (f.app x)) ∧
      y ∈ Set.range (ptMap (ofPoint (f.app x))) := by
  obtain ⟨A,z,hz,q,rfl⟩ := IsScheme.exists_chart y
  obtain ⟨s,hs,x,hx⟩ := (h z q).exists_away
  obtain ⟨r,hr⟩ := exists_primeMap_toAway hs
  refine ⟨_,x,?_⟩
  rw [hx, range_ptMap_ofPoint]
  exact ⟨hz.away s, r, by rw [point_map, hr]⟩

variable (p : Scene Y D) [ChartedAPI R.k]

lemma screen_proper (v : Y.Valid) : PQPProper p.screen :=
  (v.charted.red_proper p.s.closed).comp v.proper

variable [S.DuneLaw]

lemma canvas (b : PerfectQP p.Base) (x : p.Base.Pt) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (c : Canvas p B), OpenImm c.location ∧
      x ∈ Set.range (ptMap c.location) := by
  have := b.qcSepScheme
  have := b.charted.isPerfect R.p
  obtain ⟨B,l,o,r⟩ := chart_lift (DuneLaw.lift p.a) x
  have := (isPerfect_spec R.p B).mp (o.isPerfect R.p)
  obtain ⟨badge,h⟩ := Badge.exists_seal_top l
  exact ⟨_,this, ⟨_,badge,h.pole⟩, o,r⟩

lemma museum [TargetLocal (k := R.k) Separated] (g : Gallery S) (v : Y.Valid) :
    House p.Plate := by
  have b : PerfectQP p.Base := g.loci _
  have := b.qcSepScheme
  have := b.charted.isPerfect R.p
  refine checkHouse (f := p.fixed.folio) b (g.closed _) fun x => ?_
  obtain ⟨B,h,c,o,r⟩ := p.canvas b x
  refine ⟨Spec B, c.location,o,r,?_⟩
  have w : PQPProper c.projection := (p.screen_proper v).base (pb.isPullback _ _)
  have t : PerfectQP c.Work := w.rep.domain (b.openImm o)
  have := t.qcSepScheme
  have := t.charted.isPerfect R.p
  have := o.isPerfect R.p
  obtain ⟨e,_,i⟩ := c.sitter.chart
  have d : pb.snd p.fixed.folio c.location = e.inv ≫ c.projection :=
    by rw [← i, Iso.inv_hom_id_assoc]
  rw [d]
  exact (PQPProper.of_isIso _).comp w

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
