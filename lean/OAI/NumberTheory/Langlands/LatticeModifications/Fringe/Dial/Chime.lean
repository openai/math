module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Tight
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Band

/-!
# Endpoint map and radiality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

namespace Dial

variable [ChartedAPI k] (D : Dial p k n d)

abbrev tip := D.flag.v (Fin.last d)

lemma tip_box : lat.Box d D.tip.classify := by
  have e {A : CommAlgCat.{0} k} [PerfectRing A p] (x : D.base A) :
      lat.lattice (D.tip.classify.app x) = (D.flag.atPt x).v (Fin.last d) := by
    rw [D.tip.classify_app,lat.lattice_pt]
    rfl
  constructor
  · intro A _ x
    rw [e]
    exact ((D.flag.atPt x).anti_strip (Fin.zero_le _)).trans_eq (D.starts x)
  · intro A _ x
    have h := (D.flag.atPt x).floor (Fin.last d)
    rw [Ribbon.atPt_v,D.starts x] at h
    rw [e]
    exact h
  · intro K _ _ _ _ x
    have h := (D.flag.atPt x).gap
    rw [Ribbon.atPt_v,D.starts x,Lat.mass_std] at h
    rw [e]
    omega

def chime : D.base ⟶ Tube p k n d := (tube_lift D.tip_box).choose

lemma chime_tip (x : D.base A) :
    tipped p k n d (D.chime.app x) = (D.flag.atPt x).v (Fin.last d) := by
  have h : D.chime ≫ tube p k n d = D.tip.classify := (tube_lift D.tip_box).choose_spec
  unfold tipped
  rw [← comp_app,h,D.tip.classify_app,lat.lattice_pt]
  rfl

variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

lemma chime_onto (y : Tube p k n d (CommAlgCat.of k K)) :
    ∃ x, D.chime.app x = y := by
  obtain ⟨w,hw,ew⟩ := strip_exists (d := d) (tube_box.below y)
    (by rw [Lat.mass_std,tube_box.colength K y]; omega)
  obtain ⟨x,rfl⟩ := D.onto w hw
  exact ⟨x,tipped_inj ((D.chime_tip x).trans ew)⟩

lemma chime_surj : Function.Surjective (ptMap D.chime) := by
  intro t
  obtain ⟨K,_,_,_,_,y,rfl⟩ := pointPerfect p t
  obtain ⟨x,rfl⟩ := D.chime_onto y
  exact ⟨_,ptMap_point ..⟩

lemma chime_still (I : Interval (k := k) K) [PerfectRing I.A p] : Still I D.chime := by
  intro y
  let L := Lat.std p n (CommAlgCat.of k K)
  let M := tipped p k n d y
  have lift (w : Band d L M) : ∃ x : Fiber D.chime y, D.flag.atPt x.val = w.val := by
    obtain ⟨x,hx⟩ := D.onto w.val w.property.1
    refine ⟨⟨x,tipped_inj ?_⟩,hx⟩
    rw [chime_tip,hx,w.property.2]
  choose f hf using lift
  apply (Band.steady I d L M).of_surjection f
  · intro x
    have e : (D.flag.atPt x.val).v (Fin.last d) = M := by rw [← chime_tip,x.property]
    exact ⟨⟨_,D.starts x.val,e⟩,Subtype.ext (D.inj (hf _))⟩
  · intro w
    obtain ⟨x,hx⟩ := D.onto w.val (w.property.1.trans (Lat.map_std _))
    have e : D.chime.app x = (Tube p k n d).map I.ofK y := by
      apply tipped_inj
      rw [chime_tip,hx,w.property.2,← tipped_map]
    refine ⟨⟨x,e⟩,fun t => Subtype.ext (D.inj ?_)⟩
    change D.flag.atPt (D.base.map (I.atK t) x) = _
    rw [hf,← Ribbon.base_atPt,hx]
    rfl

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
