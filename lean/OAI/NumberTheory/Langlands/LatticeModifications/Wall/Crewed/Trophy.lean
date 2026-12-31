module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Separate
public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp

/-!
# The prize stamp as fee
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

section

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {t : Parameter G} {D : EStamp G}

lemma vertical_of_good (h : t.sec.zeroSetᶜ ⊆ D.ideal.good) :
    D.Vertical t := by
  intro A x hx
  rw [D.ideal.val_eq_top]
  intro p
  apply h
  rw [Set.mem_compl_iff, t.point_zeroSet]
  exact fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hx)

lemma ofIdeal_vertical (v : D.Vertical t) :
    VHeight.ofIdeal t D.ideal = VHeight.ofDiv t v.toVDiv := by
    refine (VHeight.ofIdeal_ofSec_sec (t := t) D.stamp).symm.trans ?_
    change VHeight.ofIdeal t (QIdeal.Stamp.ofSec v.toVLine.line.val D.sec).ideal =
      VHeight.ofDiv t v.toVLine.div
    exact VHeight.ofIdeal_stamp v.extends_sec

lemma cls_vertical (v : D.Vertical t) :
    VDivR.cls (RealCoeff.of v.toVDiv) = -EPicR.cls D.L := by
  rw [VDivR.cls_of]
  change RealCoeff.of D.L.dual.cls = _
  rw [ELine.cls_dual, map_neg]
  rfl

end

namespace Prize
variable {M : Farm O} {N : Farm P} {f : N.Map M} {I : QIdeal M.space}
variable {D : EStamp N.gd} (d : Prize f I D)

include d

lemma vert : D.Vertical N.param := vertical_of_good d.vertical

def fee : VDivR N.param := RealCoeff.of d.vert.toVDiv

lemma eff : VDivR.Eff d.fee := VDivR.eff_of d.vert.effective

lemma cl : -N.cl d.fee = EPicR.cls (D.pull N.gdSp).L := by
  rw [Farm.cl, LinearMap.comp_apply, fee, cls_vertical, map_neg, neg_neg, EPicR.pull_cls]
  rfl

lemma height :
    VHeight.ofIdeal N.param (I.pull f.map) = VHeight.ofDiv _ d.vert.toVDiv :=
  d.ideal ▸ ofIdeal_vertical d.vert

variable (r : N.param.Regular)
include r

lemma supp :
    VDivR.supp d.fee = D.ideal.vanishing :=
  (VDivR.supp_of r d.vert.effective).trans ((d.vert.supp r).trans (compl_compl _))

lemma supp_special :
    N.supp d.fee = (D.pull N.gdSp).ideal.vanishing := by
  rw [Farm.supp, d.supp r, ← QIdeal.vanishing_pull]
  rfl

lemma supp_sec : VDivR.supp d.fee = D.stamp.sec.zeroSet := by
  rw [d.supp r, D.stamp.sec.zeroSet_eq, D.stamp.nonvanishing_sec]
  exact (compl_compl _).symm

omit d r in
lemma range_zeros {k : Type} [CommRing k] {X : Space k} (J : QIdeal X) :
    Set.range (ptMap J.zeros.ι) = J.vanishing := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    cases p with
    | point A x q =>
      rw [ptMap_point]
      change J.val x.1 ≤ q.asIdeal
      exact x.2.le.trans bot_le
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    intro h
    have e : J.val x = ⊥ := bot_unique h
    let y : J.zeros.space _ := ⟨x, e⟩
    exact ⟨point y ⊥, ptMap_point J.zeros.ι y ⊥⟩

lemma claims {K : QIdeal M.special.space}
    (e : (D.pull N.gdSp).stamp.ideal = K.pull f.special.map) :
    f.transplant.Claims K d.fee := by
  refine ⟨d.eff, ?_, _, e, d.cl.symm⟩
  rw [d.supp_special r, range_zeros]
  change (D.pull N.gdSp).stamp.ideal.vanishing = _
  rw [e, QIdeal.vanishing_pull]
  rfl

end Prize
end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
