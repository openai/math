module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Sun
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Closing up the roots inside the affine chart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open Langlands

open Langlands.AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}
variable {A : CommAlgCat.{0} k}

set_option backward.isDefEq.respectTransparency.types false in
omit [ZeroCast k p] [PerfectRing k p] in
lemma glass {V Z : Space k} (j : V ⟶ Z) (q : Z ⟶ Spec A)
    (uc : UniversallyClosed q) (o : OpenImm j)
    (ha : Affine (j ≫ q)) (ht : LocallyFiniteType (j ≫ q))
    {S : Set Z.Pt} (hc : IsClosed S) (hr : S ⊆ Set.range (ptMap j)) :
    ∃ (C : CommAlgCat.{0} k) (v : V C),
      (show A ⟶ C from (j ≫ q).app v).hom.toRingHom.Finite ∧
      ∀ {K : Type} [Field K] [Algebra k K] (x : V (CC K)),
        point (j.app x) ⊥ ∈ S ↔ ∃ φ, V.map φ v = x := by
  have hv := ha.isAffine (.spec _)
  have := hv.scheme
  let T := ptMap j ⁻¹' S
  let R := V.red T
  have hι : ClosedImm R.ι := closedImm_red (hc.preimage (continuous_ptMap _))
  obtain ⟨C, ⟨e⟩⟩ := hι.affine.isAffine hv
  let w := e.hom ≫ R.ι
  refine ⟨C, w.app (𝟙 _), ?_, ?_⟩
  · have hw : ClosedImm w := (.of_isIso _ : ClosedImm _).comp hι
    have hi : ClosedImm (R.ι ≫ j) := by
      apply (hι.immersion.comp o.immersion).closedImm
      rw [show ptMap (R.ι ≫ j) = ptMap j ∘ ptMap (V.red T).ι from funext (ptMap_comp _ _),
        Set.range_comp,range_red,Set.image_preimage_eq_of_subset hr]
      exact hc
    have hz : ClosedImm (w ≫ j) := by
      rw [show w ≫ j = e.hom ≫ R.ι ≫ j by simp [w]]
      exact (.of_isIso _ : ClosedImm _).comp hi
    apply (finiteMap_spec _).mp
    rw [show Spec.map ((j ≫ q).app _) = w ≫ j ≫ q by apply ext_spec; simp]
    have hu := hz.universallyClosed.comp uc
    rw [Category.assoc] at hu
    exact (hu.integralMap (hw.affine.comp ha)).finiteMap_of
      (hw.finiteMap.proper.finiteType.locallyFiniteType.comp ht)
  · intro K _ _ x
    rw [← ptMap_point]
    change point x ⊥ ∈ T ↔ _
    rw [show point x ⊥ ∈ T ↔ R.mem x by
      rw [mem_red_iff]
      exact ⟨fun hx p => (Subsingleton.elim (⊥ : PrimeSpectrum K) p) ▸ hx, fun h => h _⟩]
    have eφ (φ : C ⟶ CC K) : V.map φ (w.app (𝟙 _)) = (e.hom.app φ).1 := by
      rw [← w.naturality,show (Spec C).map φ (𝟙 _) = φ from Category.id_comp φ]
      rfl
    simp_rw [eφ]
    constructor
    · intro h
      obtain ⟨φ,hφ⟩ := ((isIso_iff_bijective e.hom).mp inferInstance (CC K)).surjective ⟨x,h⟩
      exact ⟨φ,by rw [hφ]⟩
    · rintro ⟨φ,rfl⟩
      exact (e.hom.app φ).2

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable {F : Family p n d X Y} {s : Seed p n d k}
variable {S : Set (ProjSpace X (Index n d)).Pt}
variable {a : Spec A ⟶ X}

variable (p) in
structure Over (S : Set (P).Pt) (a : Spec A ⟶ X) {C : CommAlgCat.{0} k}
    (i : A ⟶ C) (v : U C) : Prop where
  base : v.1 = a.app i
  inPt {K : Type} [Field K] [Algebra k K] (φ : C ⟶ CC K) :
    point ((j₀).app ((U).map φ v)) ⊥ ∈ S
  lift {K : Type} [Field K] [Algebra k K] [PerfectRing K p] (r : A ⟶ CC K) (x : U (CC K))
    (e : x.1 = a.app r) (hx : point ((j₀).app x) ⊥ ∈ S) :
    ∃ φ : C ⟶ CC K, i ≫ φ = r ∧ (U).map φ v = x

lemma over [RootProjective k] (hs : Screen F s S)
    (ha : ∀ x, ptMap a x ∈ clearSky s S) :
    ∃ (C : CommAlgCat.{0} k) (i : A ⟶ C) (v : U C),
      Over p S a i v ∧ i.hom.toRingHom.Finite := by
  let q := π X I
  let b := pb.fst q a
  let c := pb.snd q a
  have hc : IsPullback b c q a := pb.isPullback ..
  let u := pb.fst j₀ b
  let j := pb.snd j₀ b
  have hj : IsPullback u j j₀ b := pb.isPullback ..
  have hu := hj.paste_vert hc
  rw [show j₀ ≫ q = AffSpace.π _ _ from rfl] at hu
  have hr : ptMap b ⁻¹' S ⊆ Set.range (ptMap j) := by
    rw [hj.flip.range_ptMap]
    intro z hz
    have h : ptMap q (ptMap b z) ∈ clearSky s S := by
      rw [← ptMap_comp,hc.w,ptMap_comp]
      exact ha _
    obtain ⟨x,-,e⟩ := clear_mem s hz h
    exact ⟨_,e⟩
  obtain ⟨C,z,hfin,hz⟩ := glass j c ((RootProjective.uc _ _).base hc)
    ((openImm_chart _ _).base hj)
    ((AffSpace.affine_π _ _).base hu)
    ((AffSpace.smooth_π _ _).locallyFinitePresentation.locallyFiniteType.base hu)
    (hs.1.preimage (continuous_ptMap b)) hr
  refine ⟨C,_,u.app z,⟨hu.w_app z, ?_, ?_⟩,hfin⟩
  · intro K _ _ φ
    rw [← u.naturality, hj.w_app, ← ptMap_point]
    exact (hz _).mpr ⟨_,rfl⟩
  · intro K _ _ _ r x e hx
    obtain ⟨t,rfl,rfl⟩ := hu.exists_app x r e
    rw [hj.w_app,← ptMap_point] at hx
    obtain ⟨φ,rfl⟩ := (hz _).mp hx
    exact ⟨φ, ((j ≫ c).naturality _ _).symm, (u.naturality _ _).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
