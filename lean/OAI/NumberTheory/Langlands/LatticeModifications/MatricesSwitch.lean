module

public import OAI.NumberTheory.Langlands.AG.Op.Vanish
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
public import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-!
# Jumping through ghost labels

On affine tests a vanishing persists whether we label a lattice one
way or another *even without any equivariance of the target*: jump
from label 0 to label 1 along an affine cylinder and specialize.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Switch
open AG Space

-- Like the construction in CylinderProof; we also want oriented homotopy
-- and the disjoint sections as geometric maps.
variable {k : Type} [Field k]

abbrev cyl (X : Space k) := (QC.unit X).total

def cylAff (X : Space k) : AffSpace X Unit ≅ cyl X where
  hom := {
    app x := ⟨x.1,x.2 ()⟩
    naturality _ _ := rfl }
  inv := {
    app x := (x.1,fun _ => x.2)
    naturality _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma cylAffine (A : CommAlgCat.{0} k) : IsAffine (cyl (Spec A)) :=
  ⟨_,⟨asIso (AffSpace.ofSpec ..) ≪≫ cylAff _⟩⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma specCover {Y : Space k} (hy : IsAffine Y) :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p)
      (e : Spec A ⟶ Y.perfection p), IsIso e := by
  obtain ⟨A,⟨e⟩⟩ := hy.perfection p
  exact ⟨A, (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p),
    e.hom,inferInstance⟩

variable (k) [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k]

lemma drum (A : CommAlgCat.{0} k) [PerfectRing A p] :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p)
      (q : Spec B ⟶ Spec A) (i j : Spec A ⟶ Spec B),
      BHomotopy q ∧ i ≫ q = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧
      ∀ x y, ptMap i x ≠ ptMap j y := by
  obtain ⟨B,hB,e,he⟩ := specCover p (cylAffine A)
  let m := e ≫ perfection.proj p _
  have hm : PerfectEquiv p m := (PerfectEquiv.of_isIso p e).comp (.proj p _)
  let ξ := m.app (𝟙 _)
  let M := QC.unit (Spec A)
  have hz : BHomotopy (m ≫ M.totalProj) := by
    have : Zariski (cyl (Spec A)) := by
      obtain ⟨_,⟨e'⟩⟩ := cylAffine A
      exact .of_iso e'
    exact hm.homotopy.bhomotopy.comp (total_homotopy (QC.unit_isLine _)).bhomotopy
  have lift (x : A) : ∃ s : B ⟶ A, ξ.1 ≫ s = 𝟙 A ∧ s ξ.2 = x := by
    obtain ⟨s,hs⟩ := (hm A).2 ⟨𝟙 A,x⟩
    have h : (cyl (Spec A)).map s ξ = _ :=
      (m.naturality s _).symm.trans hs
    exact ⟨s,congrArg Sigma.fst h, congrArg (fun z : cyl (Spec A) A => (z.2 : A)) h⟩
  obtain ⟨s,hs,z⟩ := lift 0
  obtain ⟨t,ht,o⟩ := lift 1
  have hq : BHomotopy (Spec.map ξ.1) := by
    rw [show Spec.map ξ.1 = _ from ofPoint_app_id (m ≫ M.totalProj)]
    exact hz
  refine ⟨B,hB,_,Spec.map s,Spec.map t,hq,congrArg Spec.map hs,
    congrArg Spec.map ht, fun x y h => ?_⟩
  have a : ξ.2 ∈ (ptSpec B (ptMap (Spec.map s) x)).asIdeal := by
    rw [ptSpec_ptMap]
    change s ξ.2 ∈ (ptSpec A x).asIdeal
    rw [z]; exact Ideal.zero_mem _
  rw [h, ptSpec_ptMap] at a
  change t ξ.2 ∈ (ptSpec A y).asIdeal at a
  rw [o] at a
  exact (ptSpec A y).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr a)

end OAI.NumberTheory.Langlands.LatticeModifications.Switch

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space
open Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}

-- Variant of Source, switching along arbitrary subset of primes
namespace Gauge
namespace Blend

section

variable {R S : Type} [CommRing R] [CommRing S]

open Ghost

def combine (x : Set (PrimeSpectrum R)) (g h : MatFamily n E (Ghost p R)) :
    MatFamily n E (Ghost p R) :=
  fun i => Matrix.of fun j k => mk fun q =>
    eval q ((if q ∈ x then g else h) i j k)

lemma eval_combine (x : Set (PrimeSpectrum R)) (g h : MatFamily n E (Ghost p R)) (q) :
    MatFamily.map (eval q) (combine x g h) =
      MatFamily.map (eval q) (if q ∈ x then g else h) :=
  funext fun _ => Matrix.ext fun _ _ => eval_mk ..

lemma mat_ext {g h : MatFamily n E (Ghost p R)}
    (e : ∀ q, MatFamily.map (eval q) g = MatFamily.map (eval q) h) : g = h :=
  funext fun i => Matrix.ext fun j k =>
    Ghost.ext fun q => congrArg (fun m => m i j k) (e q)

def switch (x : Set (PrimeSpectrum R)) (g h : Gauge n E (Ghost p R)) : Gauge n E (Ghost p R) :=
  ofMatrix (combine x (matrix g) (matrix h)) (combine x (matrix g⁻¹) (matrix h⁻¹))
    (mat_ext fun q => by
      rw [map_mul,eval_combine,eval_combine]
      split <;> rw [← map_mul,matrix_mul_matrix_inv])
    (mat_ext fun q => by
      rw [map_mul,eval_combine,eval_combine]
      split <;> rw [← map_mul,matrix_inv_mul_matrix])

lemma map_cond (x : Set (PrimeSpectrum R)) (g h m : Gauge n E (Ghost p R)) (φ : R →+* S)
    (hm : ∀ q : PrimeSpectrum S, (if PrimeSpectrum.comap φ q ∈ x then g else h) = m) :
    Gauge.map (Ghost.map φ) (switch x g h) = Gauge.map (Ghost.map φ) m := by
  apply matrix_injective
  rw [matrix_map,matrix_map]
  refine funext fun i => Matrix.ext fun j k => Ghost.ext fun q => ?_
  change eval q (Ghost.map φ (combine x (matrix g) (matrix h) i j k)) =
    eval q (Ghost.map φ (matrix m i j k))
  rw [eval_map _ _ rfl,eval_map _ _ rfl]
  rw [← hm q]
  simp only [combine,Matrix.of_apply,eval_mk]
  split <;> rfl

end
end Blend
end Gauge

namespace isoJet

variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {A B : CommAlgCat.{0} k} [PerfectRing A p] {l : ℕ∞}

lemma jump (hl : 0 < l) (u v : Spec A ⟶ isoJet p k n E l)
    (e : u ≫ src .. = v ≫ src ..) (s : Set (Spec A).Pt) :
    ∃ w : Spec A ⟶ isoJet p k n E l,
      ∀ (B : CommAlgCat.{0} k) [PerfectRing B p] (f : Spec B ⟶ Spec A),
        (Set.range (ptMap f) ⊆ s → f ≫ w = f ≫ u) ∧
        (Set.range (ptMap f) ⊆ sᶜ → f ≫ w = f ≫ v) := by
  obtain ⟨L,g,eg⟩ := exists_pt hl (u.app (𝟙 A))
  obtain ⟨h,eh⟩ := exists_pt_of_src hl (v.app (𝟙 A)) (L := L) (by
    erw [← Space.comp_app,← e, Space.comp_app]
    exact eg ▸ src_pt ..)
  let S := (ptSpec A).symm ⁻¹' s
  refine ⟨ofPoint (pt l L (Gauge.Blend.switch S g h)),?_⟩
  intro B _ f
  obtain ⟨φ,rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, ofPoint_app_id f⟩
  rw [← ofPoint_app_id u, ← ofPoint_app_id v]
  rw [← eg,← eh]
  have mem (q) : (ptSpec A).symm (PrimeSpectrum.comap φ.hom.toRingHom q)
      ∈ Set.range (ptMap (Spec.map φ)) :=
    ⟨(ptSpec B).symm q, (ptSpec A).injective (by simp [ptSpec_ptMap]; rfl)⟩
  simp only [← ofPoint_map,map_pt]
  constructor
  · intro hf
    rw [Gauge.Blend.map_cond S g h g]
    exact fun q => ite_eq_left (hf (mem q))
  · intro hf
    rw [Gauge.Blend.map_cond S g h h]
    exact fun q => ite_eq_right (hf (mem q))

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [AffineHomotopyAPI k] [ChowModelAPI k]

public lemma transfer [Finite E] [Good (Spec A)] (hl : 0 < l) (a : Spec A ⟶ isoJet p k n E l)
    {Y : Space k} {f : Y ⟶ latSpace p k n E} {α : Op f}
    (hf : BRep f) (ha : α.Vanishes (a ≫ tgt ..)) :
    α.Vanishes (a ≫ src ..) := by
  obtain ⟨B,_,q,i,b,hq,ei,eb,hn⟩ := Switch.drum k p A
  have := hq.rep.source
  let s := Set.range (ptMap i)
  obtain ⟨w,hw⟩ := jump hl (q ≫ a ≫ src .. ≫ refl ..) (q ≫ a) (by simp) s
  have h : i ≫ w ≫ tgt .. = a ≫ src .. := by
    rw [← Category.assoc,(hw _ i).1 (Set.Subset.refl s), ← Category.assoc i,ei]
    simp
  obtain ⟨_,_,_,r⟩ := obtain_pb f (w ≫ tgt ..)
  rw [← h, ← Op.vanishes_base r]
  have hs : IsClosed s := (CycleAPI.closedMap (hq.rep.sec ei)).isClosed_range
  let j := ((Spec B).onSet sᶜ).ι
  have hj : OpenImm j := openImm_onSet hs.isOpen_compl
  have ej : Set.range (ptMap j) = sᶜ := range_ptMap_onSet _
  apply Op.specialization hq ei eb hn hj (by rw [ej,compl_compl]) (hf.base r)
  rw [Op.vanishes_base r]
  have := hj.bsmooth.rep.source
  obtain ⟨C,_,u,hu⟩ := spec_basis p ((Spec B).onSet sᶜ).space
  have e := (hw _ (u ≫ j)).2 (by
    rintro _ ⟨x,rfl⟩
    apply ej.le; rw [ptMap_comp]
    exact Set.mem_range_self _)
  intro _ _ d m
  obtain ⟨_,_,_,z⟩ := obtain_pb d u
  have hv : α.Vanishes (u ≫ j ≫ w ≫ tgt ..) := by
    rw [← Category.assoc u,← Category.assoc,e,
      Category.assoc, Category.assoc, Category.assoc]
    exact (((ha.comp q).comp j).comp u)
  apply (hu.bijective (hf.base m) z).1
  change Op.baseₗ z (α.base m) = Op.baseₗ z 0
  rw [map_zero,Op.baseₗ_apply,Op.base_base,hv]

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
