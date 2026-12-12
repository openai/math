module

public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! API for finite coproducts in SFT. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u v
variable {S : Scheme.{u}} {ι : Type v} [Finite ι] (A : ι → SFT S)

def sigmaIso : (∐ A).X ≅ ∐ fun i => (A i).X :=
  PreservesCoproduct.iso (forget S) A

@[reassoc (attr := simp)] theorem sigmaIso_hom (i : ι) :
    (Sigma.ι A i).hom ≫ (sigmaIso A).hom = Sigma.ι (fun i => (A i).X) i :=
  by
    rw [← Iso.eq_comp_inv]
    exact (ι_comp_sigmaComparison (forget S) A i).symm

@[reassoc (attr := simp)] theorem sigmaIso_inv (i : ι) :
    Sigma.ι (fun i => (A i).X) i ≫ (sigmaIso A).inv = (Sigma.ι A i).hom := by
  rw [← sigmaIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
instance (i : ι) : IsOpenImmersion (Sigma.ι A i).hom := by
  rw [← sigmaIso_inv]
  have : IsOpenImmersion (Sigma.ι (fun i => (A i).X) i) :=
    inferInstanceAs (IsOpenImmersion ((sigmaOpenCover (fun i => (A i).X)).f i))
  infer_instance


theorem exists_sigmaι (x : (∐ A).X) :
    ∃ i y, (Sigma.ι A i).hom y = x := by
  obtain ⟨i,y,h⟩ := (sigmaOpenCover (fun i => (A i).X)).exists_eq ((sigmaIso A).hom x)
  refine ⟨i,y, (sigmaIso A).hom.isOpenEmbedding.injective ?_⟩
  erw [← Scheme.Hom.comp_apply, sigmaIso_hom]
  exact h

def sigmaCover : (∐ A).X.OpenCover :=
  Scheme.Cover.mkOfCovers _ _ (fun i => (Sigma.ι A i).hom) (exists_sigmaι A)

theorem sigma_local_iff {P : MorphismProperty Scheme} [IsZariskiLocalAtSource P] :
    P (∐ A).π ↔ ∀ i, P (A i).π := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (sigmaCover A)]
  exact forall_congr' fun i => by
    change P ((Sigma.ι A i).hom ≫ _) ↔ _
    rw [(Sigma.ι A i).over]

theorem disjoint_range_sigmaι {i j : ι} (h : i ≠ j) :
    Disjoint (Set.range (Sigma.ι A i).hom) (Set.range (Sigma.ι A j).hom) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  apply h
  rw [← sigmaIso_inv, ← sigmaIso_inv, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
  have := (sigmaIso A).inv.isOpenEmbedding.injective e.symm
  exact congrArg Sigma.fst ((sigmaι_eq_iff ..).mp this)

instance (i : ι) : IsClosedImmersion (Sigma.ι A i).hom := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨j,y,rfl⟩ := exists_sigmaι A x
  have h : j ≠ i := by
    rintro rfl
    exact hx ⟨y,rfl⟩
  exact ⟨_, Set.subset_compl_iff_disjoint_right.mpr (disjoint_range_sigmaι A h),
    (Sigma.ι A j).hom.isOpenEmbedding.isOpen_range, ⟨y,rfl⟩⟩

end AlgebraicGeometry.SFT
