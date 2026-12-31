module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.ResidueBundle
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.QCTest
import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
import OAI.NumberTheory.Langlands.AG.QC.QSum

/-! # The eigenline splitting on a split locus -/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space QC

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (D : E → Fin n → ℤ) (e : E)

public abbrev splitResidue : QC (torus p k n E) :=
  (pull (splitMap p k D ≫ pi.π _ e)).obj (lat.red p k n)

public abbrev weightLine (i : Fin n) : QC (torus p k n E) :=
  (pull (pi.π _ (e,i))).obj (lat.red p k 1)

omit [Finite E] in
public lemma weightLine_rank (i : Fin n) : (weightLine p k e i).HasRank 1 :=
  (lat.hasRank_red ..).pull _

abbrev sum := qsum (weightLine p k e (n := n))

variable {p k} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {L : Lines p n E A} {x : torus p k n E A} (hx : Lats.pt L = x)

include hx

public lemma splitMap_eq : (split D L e).pt = (splitMap p k D).app x e := by
  rw [← hx, splitMap_pt]; rfl

omit [Finite E] in
public lemma line_eq (i : Fin n) : (L (e,i)).pt = x (e,i) := congrFun hx _


omit hx in
@[expose] public def unshift (L : Lines p n E A) (i : Fin n) :
    (twistLines D L (e,i)).sub ≃ₗ[WittVector p A] (L (e,i)).sub :=
  (Lat.transportEquiv (Lat.scale (D e i)) _).symm

omit hx [Finite E] [PerfectRing k p] in
public lemma unshift_val (i : Fin n) (v : (twistLines D L (e,i)).sub) :
    (unshift D e L i v).val = Lat.scale (-D e i) v.val := by
  rw [Lat.scale_neg, LinearEquiv.eq_symm_apply]
  exact congrArg Subtype.val ((unshift D e L i).symm_apply_apply v)


def lineIso (i : Fin n) :
    (twistLines D L (e,i)).Red ≃ₗ[A] (weightLine p k e i).obj x :=
  (Lat.isBC_red _).compare ((lat.isBC_residue (line_eq e hx i)).comp
    (IsBC.equiv (unshift D e L i)))

def iso : (splitResidue p k D e).obj x ≃ₗ[A] (sum p k e).obj x :=
  (lat.redEquiv (splitMap_eq D e hx)).symm.trans <|
  (Lat.redDiag _).trans (LinearEquiv.piCongrRight (lineIso D e hx))

omit hx in
@[expose] public def unpack (L : Lines p n E A) (v : (split D L e).sub) (i : Fin n) :=
  unshift D e L i (Lat.diagEquiv _ v i)

lemma iso_red (v : (split D L e).Red) (i : Fin n) :
    iso D e hx (lat.redEquiv (splitMap_eq D e hx) v) i =
      lineIso D e hx i (Lat.redDiag _ v i) :=
  congrArg (fun w => lineIso D e hx i (Lat.redDiag _ w i))
    ((lat.redEquiv (splitMap_eq D e hx)).symm_apply_apply v)

lemma iso_apply (v : (split D L e).sub) (i : Fin n) :
    iso D e hx (lat.residue (splitMap_eq D e hx) v) i =
      lat.residue (line_eq e hx i) (unpack D e L v i) := by
  rw [← lat.redEquiv_red, iso_red]; unfold split; erw [Lat.redDiag_apply]
  exact (Lat.isBC_red _).compare_apply ((lat.isBC_residue (line_eq e hx i)).comp
    (IsBC.equiv (unshift D e L i))) _

omit hx

def iso' (x : torus p k n E A) :=
  iso D e (Lats.pt_bijective.surjective x).choose_spec

include hx in
lemma iso'_eq : iso' D e x = iso D e hx := by
  obtain rfl := Lats.pt_bijective.injective (hx.trans (Lats.pt_bijective.surjective x).choose_spec.symm)
  rfl

lemma natural {y} (φ : A ⟶ B) (h : (torus ..).map φ x = y) (m) :
    iso' D e y ((splitResidue ..).map φ h m) = (sum ..).map φ h (iso' D e x m) := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  let M := Lats.map φ.hom.toRingHom L
  have hy : Lats.pt M = y := by rw [show Lats.pt M = _ from Lats.pt_map ..,hx,h]
  have ex := splitMap_eq D e hx
  have ey := splitMap_eq D e hy
  obtain ⟨v,rfl⟩ := (lat.redEquiv ex).surjective m
  obtain ⟨v,rfl⟩ := Lat.surjective_red _ v
  let w : (split D M e).sub :=
    ⟨Lat.mapVec φ.hom.toRingHom v.val, by
      rw [show split D M = _ from split_map _ _ _]
      exact ((split D L e).baseMap _ v).property⟩
  have mapeq : (splitResidue p k D e).map φ h (lat.residue ex v) = lat.residue ey w :=
    lat.map_residue φ ex ey _ v w (fun _ => rfl)
  rw [lat.redEquiv_red,mapeq,iso'_eq D e hy,iso'_eq D e hx]
  funext i
  change _ = (weightLine p k e i).map φ h (iso D e hx (lat.residue ex v) i)
  rw [iso_apply, iso_apply]
  exact (lat.map_residue φ (line_eq e hx i) (line_eq e hy i) _
    (unpack D e L v i) (unpack D e M w i) (fun j => by
      unfold unpack
      rw [unshift_val,unshift_val]
      exact congrFun (Lat.mapVec_scale φ.hom.toRingHom _ _).symm j)).symm


variable (p k)

def allProj : splitResidue p k D e ⟶ sum p k e :=
  perfectHom p (fun x => (iso' D e x).toLinearMap) (natural D e)

variable {p k}

lemma allProj_app (x : torus p k n E A) (m) : (allProj p k D e).app x m = iso' D e x m :=
  perfectHom_app p _ _ x m

instance : IsIso (allProj p k D e) :=
  isIso_of_perfect p _ fun _ _ x => by
    rw [show (allProj p k D e).app x = _ from funext (allProj_app D e x)]
    exact (iso' D e x).bijective

variable (p k) in
public def weightProj (i : Fin n) : splitResidue p k D e ⟶ weightLine p k e i :=
  allProj p k D e ≫ sumProj _ i

public lemma weightProj_bijective {S : CommAlgCat.{0} k} (x : torus p k n E S) :
    Function.Bijective (fun v i => (weightProj p k D e i).app x v) :=
  (appEquiv (asIso (allProj p k D e)) x).bijective

include hx


lemma weightProj_spec (i : Fin n) (m) :
    (weightProj p k D e i).app x m = iso D e hx m i :=
  congrFun ((allProj_app D e x m).trans (congrArg (· m) (iso'_eq D e hx))) i

public lemma weightProj_residue (v : (split D L e).sub) (i : Fin n) :
    (weightProj p k D e i).app x (lat.residue (splitMap_eq D e hx) v) =
      lat.residue (line_eq e hx i) (unpack D e L v i) :=
  (weightProj_spec D e hx i _).trans (iso_apply ..)

public lemma weightProj_red_zero (v : (split D L e).Red) (i : Fin n) :
    (weightProj p k D e i).app x (lat.redEquiv (splitMap_eq D e hx) v) = 0 ↔
      Lat.redDiag (fun j => twistLines D L (e,j)) v i = 0 := by
  erw [weightProj_spec D e hx,iso_red]
  exact (lineIso ..).map_eq_zero_iff

public lemma weightProj_kernel (s : Finset (Fin n)) {r} (hs : s.card = r)
    (v : (split D L e).Red) :
    v ∈ (Lat.redPoint (fun j => twistLines D L (e,j)) s hs).kernel ↔
      ∀ i ∈ s, (weightProj p k D e i).app x (lat.redEquiv (splitMap_eq D e hx) v) = 0 := by
  refine Iff.trans ?_ (forall_congr' fun i => forall_congr' fun _ => (weightProj_red_zero D e hx v i).symm)
  change Lat.redProj _ s v = 0 ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
