module

public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.BShortOps
import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-! # Duality of Grassmannians -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Grass
open QC

variable {k : Type} [CommRing k] {X : Space k} (E : Bund X) {r s : ℕ}
    {A : CommAlgCat.{0} k}
    (h : E.obj.HasRank (r+s))

private lemma seq (r : ℕ) : BShort (ι E.obj r) (q E.obj r) :=
  ⟨isBundle_K r E.property, E.property.pull _, (hasRank_Q ..).isBundle,
   fun x => sePair_module_iff.mpr ⟨injective_ι x, exact_ι_q x,surjective_q _ _ x⟩⟩

public abbrev kernelBundle (r : ℕ) : Bund (Grass E.obj r) :=
  ⟨_,isBundle_K r E.property⟩

include h in
private lemma rank : (dual (kernelBundle E r)).HasRank s := by
  apply HasRank.dual
  simpa using hasRank_K r h

private def toDual : (pull (π E.obj r)).obj (dual E) ⟶ dual (kernelBundle E r) :=
  dualMap _ ((Bund.pull _).obj E) (ι ..)

private lemma surj : QC.Surjective (toDual (r := r) E) :=
  fun _ x => (seq E r).dual.appSEPair.surjective x

private def fwd (h : E.obj.HasRank (r+s)) : Grass E.obj r ⟶ Grass (dual E) s :=
  lift _ _ (rank E h) _ (surj E)

private lemma fwd_mem (x : Grass E.obj r A) (u : (dual E).obj x.base) :
    u ∈ ((fwd E h).app x).pt.kernel ↔ ∀ v ∈ x.pt.kernel, happ u v = 0 := by
  change (toDual E).app x u = 0 ↔ _
  exact ⟨fun hz v hv => congrArg (fun a : (dual (kernelBundle E r)).obj x => happ a ⟨v,hv⟩) hz, fun hh =>
    happ_ext fun v => hh v.val v.property⟩

private def bwd (h : E.obj.HasRank (r+s)) : Grass (dual E) s ⟶ Grass E.obj r :=
  lift _ _ (rank E.dual (by rw [add_comm]; exact h.dual))
    ((pull (π _ s)).map (bidualIso E).hom ≫ toDual E.dual)
    (.comp (fun _ x => (Hom.app_bijective _ x).surjective) (surj _))

private lemma bwd_mem (x : Grass (dual E) s A) (v : E.obj.obj x.base) :
    v ∈ ((bwd E h).app x).pt.kernel ↔ ∀ u ∈ x.pt.kernel, happ u v = 0 := by
  exact (fwd_mem E.dual (s := r) (by rw [add_comm]; exact h.dual) x
    ((bidualIso E).hom.app _ v)).trans (by simp)

public lemma _root_.OAI.NumberTheory.Langlands.QuotientPoint.eq_of_sub {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {x y : QuotientPoint R M r} (h : x.kernel ≤ y.kernel) :
    x = y := by
  apply QuotientPoint.ext
  refine le_antisymm h (fun v hv => (Submodule.Quotient.mk_eq_zero ..).mp ?_)
  apply x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero ..).mpr hv

/-- Passage to annihilators. -/
public def duality (h : E.obj.HasRank (r+s)) : Grass E.obj r ≅ Grass (dual E) s where
  hom := fwd E h
  inv := bwd E h
  hom_inv_id := Space.hom_ext fun _ x => by
    rw [Space.comp_app,Space.id_app]
    symm
    refine congrArg (Point.mk x.base) (QuotientPoint.eq_of_sub
      (fun v hv => (bwd_mem E h _ _).mpr fun u hu => (fwd_mem E h x u).mp hu v hv))
  inv_hom_id := Space.hom_ext fun _ x => by
    rw [Space.comp_app,Space.id_app]
    symm
    refine congrArg (Point.mk x.base) (QuotientPoint.eq_of_sub
      (fun u hu => (fwd_mem E h _ _).mpr fun v hv => (bwd_mem E h x v).mp hv u hu))

@[reassoc (attr := simp)] public lemma duality_hom_π :
    (duality E h).hom ≫ π .. = π .. := by
  exact Eq.refl (π ..)
@[reassoc (attr := simp)] public lemma duality_inv_π :
    (duality E h).inv ≫ π .. = π .. := by
  exact Eq.refl (π ..)

/-- Duality identifies the tautological quotient with the dual of the kernel. -/
public def dualityQuotient :
    (pull (duality E h).hom).obj (Q (dual E) s) ≅ dual (kernelBundle E r) :=
  liftIso _ _ (rank E h) _ (surj E)

end OAI.NumberTheory.Langlands.AG.Grass
