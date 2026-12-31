module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry

/-!
# Cartesian properties of port and lease maps
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) {Y Y' : Space R.k}
    {f : Y ⟶ S.poles} {f' : Y' ⟶ S.poles}
    {t t' m m' l l' : ℕ∞} (h : S.Fits m l) (h' : S.Fits m' l')
    (g : Y' ⟶ Y) (e : g ≫ f = f') {a : ℕ}

section

variable [RoadAPI S] (t)

abbrev leaseBase := S.leaseMap h h (le_refl t) le_rfl le_rfl g e

@[reassoc]
lemma leaseBase_snd : S.leaseBase t h g e ≫ pb.snd .. = pb.snd .. := by
  rw [leaseBase,leaseMap_snd]
  exact Space.hom_ext fun _ _ => forget_refl _

lemma leaseBase_portBase_pb :
    IsPullback (pb.fst ..) (S.leaseBase t h g e) (S.portBase t m g e) (pb.fst ..) :=
  .of_bot (by rw [portBase_shore,leaseBase_snd]; exact pb.isPullback _ _) rfl
    (pb.isPullback (S.shore ..) (S.run h))

lemma leaseBase_pb :
    IsPullback (S.leaseBase t h g e) (S.target ..) (S.target ..) g :=
  (S.leaseBase_portBase_pb t h g e).flip.paste_vert (S.portBase_pb t m g e)

variable {t} (ht : t ≤ t') (hm : m ≤ m') (hl : l ≤ l')

@[reassoc]
lemma leaseBase_lower :
    S.leaseBase t' h' g e ≫ S.lowerLease h h' ht hm hl f =
      S.lowerLease h h' ht hm hl f' ≫ S.leaseBase t h g e := by
  simp only [leaseBase,lowerLease,leaseMap_leaseMap]
  congr 1

lemma leaseBase_lower_pb :
    IsPullback (S.leaseBase t' h' g e) (S.lowerLease h h' ht hm hl f')
      (S.lowerLease h h' ht hm hl f) (S.leaseBase t h g e) :=
  .of_bot (S.leaseBase_pb t' h' g e)
    (S.leaseBase_lower ..) (S.leaseBase_pb t h g e)

@[reassoc]
lemma leaseMap_snd_fixed :
    S.leaseMap h h ht le_rfl le_rfl g e ≫ pb.snd .. = pb.snd .. := by
  rw [leaseMap_snd]
  exact Space.hom_ext fun _ _ => forget_refl _

lemma leaseMap_portMap_pb :
    IsPullback (pb.fst ..) (S.leaseMap h h ht le_rfl le_rfl g e)
      (S.portMap ht le_rfl g e) (pb.fst ..) :=
  .of_bot (by
    rw [leaseMap_snd_fixed,portMap_shore,descendTrim_refl,Category.comp_id]
    exact pb.isPullback _ _) rfl (pb.isPullback (S.shore ..) (S.run h))

end

variable [MarkerAPI R.p R.k R.n R.E]
    (r : S.PortRange a t m) (hf : S.WithinCores f a) (hm : m ≤ m') (hl : l ≤ l')
include r

private lemma corePort_cart :
    IsPullback (S.shore ..) (S.lowerPort (le_refl t) hm (S.coreIncl a))
      (S.descendTrim hm) (S.shore ..) := by
  have slot := S.hall_pb (fun i => MarkerAPI.atlas_cart (p := R.p) (σ := R.σ)
    marked.mapsBounded_piece (r i) hm)
  exact (IsPullback.of_horiz_isIso
    ⟨(S.lowerPort_quay t m (S.coreSlots a) le_rfl hm).symm⟩).paste_horiz slot

include hf

lemma port_cart :
    IsPullback (S.shore ..) (S.lowerPort (le_refl t) hm f)
      (S.descendTrim hm) (S.shore ..) := by
  have hog := (S.portBase_lower_pb hf.lift hf.lift_incl le_rfl hm).paste_horiz
    (S.corePort_cart r hm)
  rwa [portBase_shore,portBase_shore] at hog

lemma ship_cart :
    IsPullback (pb.snd ..) (S.lowerShip (le_refl t) hm f)
      (S.lowerTrim hm) (pb.snd ..) :=
  .of_bot ((pb.isPullback ..).flip.paste_vert (S.port_cart r hf hm)) rfl (pb.isPullback ..).flip

lemma lease_cart [RoadAPI S] :
    IsPullback (pb.snd ..) (S.lowerLease h h' (le_refl t) hm hl f)
      (S.forget hl) (pb.snd ..) := by
  refine .of_bot ?_ rfl (pb.isPullback ..).flip
  rw [← S.cross_run h h' hm hl]
  exact (pb.isPullback ..).flip.paste_vert (S.port_cart r hf hm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
