module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Shear
public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Splitting.Velvet
public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.AG.QCTest
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Splitting on the base
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix

namespace Comb
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {X : Space k}
  (a : X ⟶ torus p k n E) (D : E → Fin n → ℤ)
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

abbrev start := a ≫ splitMap p k D

abbrev lines (x : X A) := latSpace.lattices (a.app x)

abbrev seed (x : X A) := split D (lines a x)

lemma seed_pt (x : X A) : Lats.pt (seed a D x) = (start a D).app x :=
  (splitMap_pt ..).symm.trans (congrArg (splitMap p k D).app (latSpace.pt_lattices _))

variable (e : E)

abbrev rung (i : Fin n) (x : X A) := twistLines D (lines a x) (e, i)

abbrev field := (QC.pull (start a D)).obj (latSpace.red p k n e)

lemma diag_pt (x : X A) :
    Lat.pt (Lat.diag (fun i => rung a D e i x)) = (start a D).app x e :=
  congrFun (seed_pt a D x) e

variable [PerfectLocal p X]

omit [PerfectLocal p X] [Finite E] in
lemma rung_map (i) (φ : A ⟶ B) (x : X A) :
    (rung a D e i (X.map φ x)).pt = (lat p k 1).map φ (rung a D e i x).pt := by
  rw [← Lat.pt_map]
  congr 1
  have : Lats.map φ.hom.toRingHom (lines a x) = lines a (X.map φ x) :=
    Lats.pt_bijective.injective (by rw [Lats.pt_map, latSpace.pt_lattices,
      latSpace.pt_lattices, a.naturality])
  simp [rung, twistLines, ← this, Lats.map]

def rail (i : Fin n) : X ⟶ lat p k 1 :=
  PerfectLocal.lift p (fun x => (rung a D e i x).pt) (rung_map a D e i)

omit [Finite E] in
lemma rung_pt (i) (x : X A) : Lat.pt (rung a D e i x) = (rail a D e i).app x :=
  (PerfectLocal.lift_app p (fun x => (rung a D e i x).pt) (rung_map a D e i) x).symm

def fiber (i) := (QC.pull (rail a D e i)).obj (lat.red p k 1)

def bulb (x : X A) (i) : (rung a D e i x).Red ≃ₗ[A] (fiber a D e i).obj x :=
  lat.redEquiv (rung_pt ..)

def cut (x : X A) :
    (field a D e).obj x ≃ₗ[A] (QC.qsum (fiber a D e)).obj x :=
  ((lat.redEquiv (diag_pt ..)).symm.trans (Lat.redDiag _)).trans
    (LinearEquiv.piCongrRight (bulb a D e x))

abbrev res (x : X A) := lat.residue (diag_pt a D e x)

lemma cut_res (x : X A) (v) :
    cut a D e x (res a D e x v) = fun i => bulb a D e x i (crumb v i) := by
  erw [cut, LinearEquiv.trans_apply, LinearEquiv.trans_apply, res, ← lat.redEquiv_red,
    LinearEquiv.symm_apply_apply, Lat.redDiag_apply]
  rfl

lemma cut_map (φ : A ⟶ B) {x : X A} {y : X B} (h : X.map φ x = y) (m) :
    cut a D e y ((field a D e).map φ h m) =
      (QC.qsum (fiber a D e)).map φ h (cut a D e x m) := by
  subst h
  obtain ⟨v, rfl⟩ := (lat.redEquiv (diag_pt a D e x)).surjective m
  obtain ⟨v, rfl⟩ := Lat.surjective_red _ v
  let y := X.map φ x
  have eq := congrFun ((start a D).naturality φ x).symm e
  have map : Lat.map φ.hom.toRingHom (seed a D x e) = seed a D y e := by
    apply Lat.pt_bijective.injective
    erw [Lat.pt_map, diag_pt, diag_pt]
    exact eq
  let w : (seed a D y e).sub := ⟨(Lat.baseMap φ.hom.toRingHom _ v).val,
    map ▸ (Lat.baseMap φ.hom.toRingHom _ v).property⟩
  have f : (field a D e).map φ rfl (res a D e x v) = res a D e y w :=
    lat.map_residue φ _ _ eq v w (fun _ => rfl)
  erw [lat.redEquiv_red, f, cut_res, cut_res]
  funext i
  rw [QC.qsum_map]
  unfold bulb crumb
  erw [lat.redEquiv_red, lat.redEquiv_red]
  exact (lat.map_residue φ _ _ ((rail a D e i).naturality φ x).symm _ _ (fun _ => rfl)).symm

def mirror : field a D e ⟶ QC.qsum (fiber a D e) :=
  QC.perfectHom p (fun x => (cut a D e x).toLinearMap) (fun φ h m => cut_map a D e φ h m)

lemma mirror_app (x : X A) (v) : (mirror a D e).app x v = cut a D e x v :=
  QC.perfectHom_app p (fun x => (cut a D e x).toLinearMap) (fun φ h m => cut_map a D e φ h m) x v

instance : IsIso (mirror a D e) := by
  refine QC.isIso_of_perfect p _ (fun A _ x => ?_)
  rw [show (mirror a D e).app x = cut a D e x from funext (mirror_app a D e x)]
  exact (cut ..).bijective

def bar (i : Fin n) : fiber a D e i ⟶ field a D e :=
  QC.incl _ i ≫ inv (mirror a D e)

omit [PerfectRing A p] in
lemma sum_bar (x : X A) (v) :
    ∑ i, (bar a D e i).appL x ((mirror a D e).app x v i) = v := by
  let F := asIso (mirror a D e)
  change ∑ i, F.inv.appL x ((QC.incl _ i).app x (F.hom.app x v i)) = v
  rw [← map_sum]
  refine Eq.trans ?_ (QC.inv_hom_app F x v)
  apply congrArg (F.inv.appL x)
  simp_rw [QC.incl_app]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [h.symm]
  · simp

omit [Finite E] in
lemma fiber_line (i) : (fiber a D e i).HasRank 1 :=
  (lat.hasRank_red ..).pull _

def ribbon : Splitting (Fin n) (field a D e) where
  D := fiber a D e
  line := fiber_line a D e
  bar := bar a D e
  total x := by
    have hin := HasRank.piLine (fun i : (Finset.univ : Finset (Fin n)) => fiber_line a D e i x)
    have hout : HasRank _ ((field a D e).obj x) n := lat.hasRank_red _ _ _ _
    suffices h : Function.Surjective (Columns.block (fun i => (bar a D e i).appL x) Finset.univ) from
      ⟨hin.injective_of_surjective (by simp; exact hout) h, h⟩
    intro v
    refine ⟨fun i => (mirror a D e).app x v i, ?_⟩
    rw [Columns.block_apply]
    exact (Finset.sum_attach Finset.univ (fun i => (bar a D e i).appL x ((mirror a D e).app x v i))).trans
      (sum_bar a D e x v)

lemma total_res (x : X A) (v) :
    res a D e x v = ∑ j, ((ribbon a D e).bar j).appL x (bulb a D e x j (crumb v j)) := by
  have h := sum_bar a D e x (res a D e x v)
  erw [mirror_app, cut_res] at h
  exact h.symm

end Comb
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
