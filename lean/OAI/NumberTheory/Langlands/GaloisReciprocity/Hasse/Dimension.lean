module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension

/-!
# Pure dimension for fibers and components
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space

variable {R F K : Type} [CommRing R] [Field F] [Field K] {d : ℕ}


section
variable {S : Type} [CommRing S]

private lemma dense_spec {A B : CommAlgCat.{0} ℤ} (f : A ⟶ B)
    (h : DenseRange (primeMap f)) : DenseRange (ptMap (Spec.map f)) := by
  have e : (ptSpec A).symm ∘ primeMap f = ptMap (Spec.map f) ∘ (ptSpec B).symm := by
    ext1; apply (ptSpec A).injective; simp [ptSpec_ptMap]
  have t := (ptSpec A).symm.surjective.denseRange.comp h (ptSpec A).symm.continuous
  rw [e] at t
  exact t.of_comp

lemma dense_sp (f : R →+* S) (h : Function.Injective f) :
    DenseRange (ptMap (sp f)) := by
  apply dense_spec
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot f).mp h]
  exact bot_le

end

namespace Dim

lemma rel (X : Var F) : FibersPureDim X.obj.hom d ↔ PureDim X.obj.left d :=
  fibersPureDim_spec_iff X.smooth.locallyFiniteExpansion (Field.toIsField F) d

lemma base (f : R →+* F) (X : Var R) (h : FibersPureDim X.obj.hom d) :
    PureDim (X.change f).obj.left d :=
  h (Field.toIsField F) (pb.isPullback _ _)

lemma reflect (f : R →+* F) (hf : Function.Injective f)
    (X : Var R) (h : PureDim (X.change f).obj.left d) :
    FibersPureDim X.obj.hom d :=
  X.smooth.fibersPureDim_of_dense _ (dense_sp f hf) ((rel (X.change f)).mpr h)


lemma etale (X Y : Var F) (f : Y.obj ⟶ X.obj)
    (h : PureDim X.obj.left d) (hf : Etale f.left) : PureDim Y.obj.left d := by
  apply (rel Y).mp
  rw [← Over.w f]
  exact ((rel X).mpr h).etale X.smooth.locallyFiniteExpansion hf

lemma pieces (X : Var F) {I : Type} (Y : I → Var F)
    {i : ∀ a, (Y a).obj ⟶ X.obj} (p : HTheory.Pieces i)
    (h : ∀ a, PureDim (Y a).obj.left d) : PureDim X.obj.left d := by
  apply (rel X).mp
  apply FibersPureDim.of_etale_cover X.smooth.locallyFiniteExpansion
  intro x
  obtain ⟨a,e⟩ := p.cover x
  exact ⟨_,_,(p.openImm a).etale, by rw [Over.w]; exact (rel _).mpr (h a),e⟩

end Dim

variable {E : Type} [Field E]

lemma total_dim (P : Datum F E) (h : PureDim P.X.obj.left d) :
    PureDim P.total.obj.left d :=
  Dim.etale P.X P.total (Over.homMk P.T.π rfl) h P.T.etale

namespace CoeffSystem

lemma Identification.dimension {L M : CoeffSystem F E} (r : L.Identification M)
    (h : L.PureDimension d) : M.PureDimension d := by
  intro j
  exact Dim.pieces _ (fun i : {i // r.mask i j} => r.W i.1 j i.2) (r.right j) (fun i =>
    Dim.etale _ _ (r.l i.1 j i.2) (h i.1) ((r.left i.1).openImm ⟨j,i.2⟩).etale)


namespace GoodModel
variable [NumberField F] {L : CoeffSystem F E} {σ : E →+* ℂ} {v : FinPlace F}
  (M : L.GoodModel σ v) (h : L.PureDimension d)
include h

lemma generic :
    (M.data.change (algebraMap _ v.Comp)).PureDimension d := by
  apply M.identification.dimension
  intro i
  exact Dim.base _ (L.obj i).X ((Dim.rel _).mpr (h i))

lemma relative (j) : FibersPureDim (M.data.obj j).X.obj.hom d :=
  Dim.reflect (algebraMap _ v.Comp) (fun _ _ e => Subtype.ext e)
    _ (M.generic h j)

lemma special_pure : M.special.PureDimension d :=
  fun j => Dim.base _ (M.data.obj j).X (M.relative h j)

end GoodModel
end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
