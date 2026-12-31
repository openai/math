module

import OAI.NumberTheory.Langlands.AG.CylinderProof
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.Approximation
public import OAI.NumberTheory.Langlands.LatticeModifications.Classify
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction
import OAI.NumberTheory.Langlands.AG.Probe
public import OAI.NumberTheory.Langlands.AG.StrongDimension
import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Strict smooth factorization of lattice tests -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace Gauge
open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
variable {A B : Type} [CommRing A] [CommRing B]

lemma ghost_ext {g h : Gauge n E (Ghost p A)}
    (e : ∀ x, map (Ghost.eval x) g = map (Ghost.eval x) h) : g = h := by
  refine matrix_injective ?_
  ext i j k x
  exact congrArg (fun a => matrix a i j k) (e x)

lemma ghost_mk (g : ∀ x : PrimeSpectrum A, Gauge n E (Laurent p x.asIdeal.ResidueField)) :
    ∃ a, ∀ x, map (Ghost.eval x) a = g x := by
  let pack (f : ∀ x : PrimeSpectrum A, Gauge n E (Laurent p x.asIdeal.ResidueField)) :
      MatFamily n E (Ghost p A) := fun i => Matrix.of fun j k => Ghost.mk fun x => matrix (f x) i j k
  have ep (f) (x) : MatFamily.map (Ghost.eval x) (pack f) = matrix (f x) := by
    ext
    exact Ghost.eval_mk x _
  refine ⟨ofMatrix (pack g) (pack (fun x => (g x)⁻¹)) ?_ ?_, fun x => matrix_injective ?_⟩
  · ext i j k x
    change MatFamily.map (Ghost.eval x) (_ * _) i j k = MatFamily.map (Ghost.eval x) 1 i j k
    rw [map_mul,map_one,ep,ep]
    exact congrArg (fun a => a i j k) (matrix_mul_matrix_inv (g x))
  · ext i j k x
    change MatFamily.map (Ghost.eval x) (_ * _) i j k = MatFamily.map (Ghost.eval x) 1 i j k
    rw [map_mul,map_one,ep,ep]
    exact congrArg (fun a => a i j k) (matrix_inv_mul_matrix (g x))
  · rw [matrix_map,matrix_ofMatrix,ep]

lemma laur_lift {f : A →+* B} (hf : Function.Bijective f) (g : Gauge n E (Laurent p B)) :
    ∃ a, map (Laurent.map f) a = g := by
  let e := RingEquiv.ofBijective _ hf
  have he : f.comp e.symm = RingHom.id _ := RingHom.ext fun _ => e.apply_symm_apply _
  refine ⟨map (Laurent.map e.symm) g, ?_⟩
  rw [← map_comp_apply,← Laurent.map_comp,he,Laurent.map_id,map_id_apply]

lemma ghost_lift {f : A →+* B} (hf : Function.Surjective f) (g : Gauge n E (Ghost p B)) :
    ∃ a, map (Ghost.map f) a = g := by
  have hi := PrimeSpectrum.comap_injective_of_surjective f hf
  have hs := RingHom.surjectiveOnStalks_of_surjective hf
  have lift (x : PrimeSpectrum A) :
      ∃ b : Gauge n E (Laurent p x.asIdeal.ResidueField),
        ∀ y : PrimeSpectrum B, ∀ h : x = PrimeSpectrum.comap f y,
          map (Laurent.map (Ideal.ResidueField.map x.asIdeal y.asIdeal f
            (congrArg PrimeSpectrum.asIdeal h))) b = map (Ghost.eval y) g := by
    by_cases hx : ∃ y, x = PrimeSpectrum.comap f y
    · obtain ⟨y,rfl⟩ := hx
      obtain ⟨a,ha⟩ := laur_lift (hs.residueFieldMap_bijective
        (PrimeSpectrum.comap f y).asIdeal y.asIdeal rfl) (map (Ghost.eval y) g)
      refine ⟨a, ?_⟩
      intro y' h
      obtain rfl := hi h
      exact ha
    · exact ⟨1, fun y e => (hx ⟨y,e⟩).elim⟩
  choose b hb using lift
  obtain ⟨a,ha⟩ := ghost_mk b
  refine ⟨a,ghost_ext fun y => ?_⟩
  rw [← map_comp_apply, ← hb _ _ rfl, ← ha, ← map_comp_apply]
  congr 2
  exact RingHom.ext fun _ => Ghost.eval_map _ _ rfl

end Gauge


variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k]


lemma closedTest (X : Space k) [Good X] :
    ∃ (A B : CommAlgCat.{0} k) (_ : PerfectRing A p) (_ : PerfectRing B p)
      (f : Spec A ⟶ X) (i : Spec A ⟶ Spec B),
      BHomotopy f ∧ ClosedImm i ∧ BHomotopy (toPt (Spec B)) := by
  obtain ⟨_,u,⟨Y,_,hy,rfl⟩,hu⟩ := affine_perfection_basis p X
  obtain ⟨ι,_,j,hj,-⟩ := exists_affSpace_closed ((QP.finiteType Y).locallyFiniteType.comp
    ((OpenImm.of_isIso (ptIso k).hom).locally _)) hy
  let D := AffSpace (Spec (baseAlg k)) ι
  have da : IsAffine D := ⟨_,⟨asIso (AffSpace.ofSpec ..)⟩⟩
  obtain ⟨A,⟨a⟩⟩ := hy.perfection p
  obtain ⟨B,⟨b⟩⟩ := da.perfection p
  refine ⟨A,B,(isPerfect_spec ..).mp ((OpenImm.of_isIso a.hom).isPerfect p),
    (isPerfect_spec ..).mp ((OpenImm.of_isIso b.hom).isPerfect p),
    _,a.hom ≫ j.perfection p ≫ b.inv,(BHomotopy.iso a.hom).comp hu,
    (ClosedImm.of_isIso _).comp ((hj.perfection p).comp (.of_isIso _)),?_⟩
  have hd := da.qcSepScheme
  exact (BHomotopy.iso b.hom).comp ((PerfectEquiv.proj p D).homotopy.bhomotopy.comp
    ((BHomotopy.iso (inv (AffSpace.fromTotal ..))).comp
      ((total_homotopy (QC.free_hasRank _ ι)).bhomotopy.comp (.iso (ptIso k).inv))))


variable (n : ℕ) (E : Type)
section
omit [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k]

set_option backward.isDefEq.respectTransparency.types false in
lemma relabel {S : Space k} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {i : Spec A ⟶ Spec B} (hi : ClosedImm i) (u : Spec A ⟶ S)
    (x : Spec A ⟶ latSpace p k n E) (t : S ⟶ latSpace p k n E)
    (a : Spec A ⟶ isoJet p k n E 1)
    (es : a ≫ isoJet.src .. = x) (et : a ≫ isoJet.tgt .. = u ≫ t) :
    ∃ g, prod.lift i u ≫ g = x := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective i
  obtain ⟨L,h,e⟩ := isoJet.exists_pt zero_lt_one (a.app (𝟙 A))
  obtain ⟨b,hb⟩ := Gauge.ghost_lift (f := φ.hom.toRingHom) hi.spec (h⁻¹)
  let c := ofPoint (ghostGauge.pt (A := B) b)
  let m := latSpace.ghostAc p k n E
  refine ⟨⟨fun z => m.act (c.app z.1) (t.app z.2), ?_⟩, ?_⟩
  · intro R T f z
    rw [m.natural, ← c.naturality, ← t.naturality]
    rfl
  · apply ext_spec
    change m.act ((ghostGauge p k n E).map φ _) ((u ≫ t).app _) = _
    rw [← ghostGauge.pt_map,hb,map_inv,← et,← es,comp_app,comp_app,← e,
      isoJet.src_pt,isoJet.tgt_pt,← latSpace.ghost_pt]
    exact m.inv_act ..
end

variable [Finite E] [GrassChowAPI k] [FlatAPI k]
  [CycleAPI k] [Good (pt k)] [OpDetectAPI k] [ChowPointAPI k] [GradeLaw (Space k)]

/-- Smooth factorization of all tests into lattice space (strict, not up to ghost
labels). We use the Grassmann classifying construction for the residue bundles.
Over a final perfected affine test we can find a relabeling identifying the lattice
with this model, and extend this nuisance relabeling to an ambient perfected affine
space thanks to the pointwise definition of the ghost ring. -/
public lemma lattice_TestSmooth : TestSmooth DimLE (latSpace p k n E) := by
  intro T _ x
  obtain ⟨Z,S,f,u,t,a,α,d,hf,ha,es,et⟩ := isoJet.classifiable p k n E 1 x
  have := hf.rep.source
  obtain ⟨A,B,_,_,v,i,hv,hi,hb⟩ := closedTest p k Z
  obtain ⟨g,eg⟩ := relabel p k n E hi (v ≫ u) (v ≫ f ≫ x) t (v ≫ a)
    (by rw [Category.assoc,es]) (by rw [Category.assoc,et,Category.assoc])
  obtain ⟨β,r,hr⟩ := hb.base (prod.isPullback _ S)
  have hs := ha.thenAs hr.toStrong (show _ = toPt _ from rfl)
  have := hs.rep.source
  have h := (pt_duality k).strong hs
  exact ⟨_,inferInstance,_,_,h,h.dimLE,g,_,v ≫ f,_,(hv.comp hf).acyclic,eg⟩

end OAI.NumberTheory.Langlands.LatticeModifications
