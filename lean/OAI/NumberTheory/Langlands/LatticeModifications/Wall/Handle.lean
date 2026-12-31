module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Patch
public import OAI.NumberTheory.Langlands.Refund
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain

/-!
# Handles

Split off the part of a vertical stamp selected along its special support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {l : ℕ} {O P : Layer S}

lemma Layer.closed_slice (O : Layer S) : ClosedImm O.spIncl := by
  let z : pt R.k ⟶ R.line :=
    { app := fun {A} _ => (0 : R.Coord A)
      naturality := fun f _ => (R.zero_map f).symm }
  have hz : ClosedImm z := by
    apply ClosedImm.of_comp _ (R.isAffine_line.affine .pt (toPt _)).separated
    change ClosedImm (𝟙 _)
    exact .of_isIso _
  apply hz.base (a := toPt _) (g := O.t)
  apply isPullback_of_app
  · ext _ x : 2
    exact x.prop.symm
  · intro _ _ _ _ e; exact Subtype.ext e
  · intro _ _ x e
    exact ⟨⟨x,e.symm⟩,rfl,rfl⟩

lemma preimage_pt_comp {k : Type} [CommRing k] {X Y Z : Space k}
    (a : X ⟶ Y) (b : Y ⟶ Z) (t : Set Z.Pt) :
    ptMap a ⁻¹' (ptMap b ⁻¹' t) = ptMap (a ≫ b) ⁻¹' t := by
  ext
  simp only [Set.mem_preimage,ptMap_comp]

namespace Drape

variable {M : Model (.plain S l) A.T} (D : Drape M)
  {X : A.Cell O} {Y : A.Cell P} (q : X.Over M)

structure Handle (v : Set (D.Q.twist O.reed q.le).space.Pt) where
  s : EStamp X.farm.gd
  part : (D.total q).Part s
  supp : (s.pull X.farm.gdSp).supp = ptMap q.proj ⁻¹' D.zone v

lemma total_supp :
    ((D.total q).pull X.farm.gdSp).supp =
      ptMap q.proj ⁻¹' (D.spiral O.reed q.le).supp :=
  (congrArg EStamp.supp (D.proj_stamp q).symm).trans (EStamp.pull_supp ..)

lemma handle_exists (b : A.Body) {v}
    (c : IsClopen v) (sv : (D.Q.twist O.reed q.le).gd.Stable v) :
    Nonempty (D.Handle q v) := by
  obtain ⟨s,hp,hs⟩ := X.M.bind O.closed_slice (b.day X) (D.total_vertical q)
    (u := ptMap q.proj ⁻¹' D.zone v)
    (by erw [D.total_supp q]; exact Set.preimage_mono (D.zone_sub v))
    ((D.zone_closed c.isClosed).preimage (continuous_ptMap _))
    (by erw [D.total_supp q,← Set.preimage_sdiff,← D.zone_compl]
        exact (D.zone_closed c.compl.isClosed).preimage (continuous_ptMap _))
    ((D.qHom.image_stable sv).preimage q.proj_equivariant.map)
  exact ⟨⟨s,hp,hs⟩⟩

def face : VDivR X.farm.param := (D.total_vertical q).imprint

lemma face_supp (b : A.Body) :
    X.farm.supp (D.face q) = ptMap q.proj ⁻¹' D.zone Set.univ := by
  rw [face,(b.day X).supp_imprint,D.total_supp,zone,Set.image_univ,D.twist_range]

namespace Handle

variable {D q} {v w : Set (D.Q.twist O.reed q.le).space.Pt} (f : D.Handle q v)

lemma vertical : f.s.Vertical X.farm.param := f.part.vertical (D.total_vertical q)

def fee : VDivR X.farm.param := f.vertical.imprint

lemma eff : f.fee.Eff := f.vertical.imprint_eff

lemma fee_supp (b : A.Body) :
    X.farm.supp f.fee = ptMap q.proj ⁻¹' D.zone v :=
  ((b.day X).supp_imprint _).trans f.supp

lemma portion (b : A.Body) : X.farm.Portion (D.face q) f.fee :=
  (b.day X).portion _ f.part

lemma same (b : A.Body) (g : D.Handle q v) : f.s.Same g.s := by
  apply f.part.unique g.part
  rw [← (b.day X).vertical_image f.vertical,← (b.day X).vertical_image g.vertical,
    f.supp,g.supp]

lemma fee_eq (b : A.Body) (g : D.Handle q v) : f.fee = g.fee :=
  f.vertical.imprint_congr _ (f.same b g)

lemma matches_patch {r : Reed S} {h : l ≤ r.level}
    (k : O.reed.Map r) {z : Set (D.Q.twist r h).space.Pt} (p : D.Patch r h z)
    (hv : v = ptMap (D.Q.swivel k q.le h) ⁻¹' z) :
    (f.s.pull X.farm.gdSp).Same (p.s.pull (q.projToTwist_equivariant r k h).map) := by
  have e := D.projToTwist_stamp q k h
  apply (f.part.pull _).unique
  · rw [← e]; exact p.part.pull _
  · rw [f.supp,EStamp.pull_supp,p.supp,hv,D.zone_pull,
      preimage_pt_comp,q.projToTwist_swivel]

def up (a : X.Arrow Y) : D.Handle (q.trans a)
    (ptMap (D.Q.swivel a.layer.reed (q.trans a).le q.le) ⁻¹' v) where
  s := f.s.pull a.farmMap.gdMap
  part := by rw [D.total_trans]; exact f.part.pull _
  supp := by
    rw [a.farmMap.pull_stamp_sp,EStamp.pull_supp,f.supp,D.zone_pull,
      preimage_pt_comp,preimage_pt_comp (q.trans a).proj,q.proj_trans a]

lemma up_fee (a : X.Arrow Y) :
    (f.up a).fee = a.transplant.fee f.fee :=
  f.vertical.imprint_pull _ _

lemma incl_portion (b : A.Body) (g : D.Handle q w) (sub : v ⊆ w) :
    X.farm.Portion g.fee f.fee := by
  have h : f.s.supp ⊆ g.s.supp := by
    rw [← (b.day X).vertical_image f.vertical,← (b.day X).vertical_image g.vertical,
      f.supp,g.supp]
    exact Set.image_mono (Set.preimage_mono (Set.image_mono sub))
  exact (b.day X).portion g.vertical (f.part.slice g.part h)

private lemma zone_disjoint (d : Disjoint v w) : Disjoint (D.zone v) (D.zone w) :=
  Set.disjoint_image_of_injective (D.qHom.twist_closed D.q_closed).pt.injective d

lemma apart (b : A.Body) (g : D.Handle q w) (d : Disjoint v w) :
    Disjoint (X.farm.supp f.fee) (X.farm.supp g.fee) := by
  rw [f.fee_supp b,g.fee_supp b]
  exact Disjoint.preimage _ (zone_disjoint (q := q) d)

def union (b : A.Body) (g : D.Handle q w) (d : Disjoint v w) :
    D.Handle q (v ∪ w) where
  s := f.s.mul g.s
  part := by
    apply f.part.join g.part
    apply (b.day X).unpeel_disjoint f.vertical
    rw [f.supp,g.supp]
    exact Disjoint.preimage _ (zone_disjoint (q := q) d)
  supp := by
    rw [EStamp.pull_mul,EStamp.mul_supp,f.supp,g.supp]
    simp only [zone,Set.image_union,Set.preimage_union]

lemma union_fee (b : A.Body) (g : D.Handle q w) (d : Disjoint v w) :
    (f.union b g d).fee = f.fee + g.fee :=
  f.vertical.imprint_mul _

lemma fee_eq_of_eq (b : A.Body) (g : D.Handle q w) (e : v = w) :
    f.fee = g.fee := by subst e; exact f.fee_eq b g

lemma empty_fee (b : A.Body) (e : v = ∅) : f.fee = 0 := by
  have d : Disjoint v v := by subst e; exact disjoint_bot_left
  have h := f.fee_eq_of_eq b (f.union b f d) (Set.union_self _).symm
  rw [union_fee] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end Handle
end Drape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
