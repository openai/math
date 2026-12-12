module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TannakaPoint
public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIsoLift
public import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor

/-!
# Concrete Tannaka identification

The reverse containment: every group or torsor point over test rings gives a
tensor isomorphism. Over ℂ, use the canonical projections already developed.
Then lift to the coordinate ring of the model and specialize.

In particular the projection maps coincide with the Tannakian ones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n)

namespace Pred.TensorIso

/-- Complex point gives a Betti tensor automorphism, by canonical projections. -/
def ofGroup (g : X.group) : X.Principal.BettiAut ℂ where
  atObj _ h := (GeneratedBy.proj h g).val
  unit h := congrArg Subtype.val (GeneratedBy.proj_unit h g)
  tens _ _ hx hy _ := GeneratedBy.proj_tens hx hy g
  natural hf hx hy := by
    rw [Coordinates.read_betti, matOver_self _ hf.rat]
    exact hf.proj_comm hx hy g

lemma evalGenerator_ofGroup (g : X.group) : (ofGroup X g).evalGenerator = g.val := by
  change (GeneratedBy.proj X.principal_self g).val = _
  erw [GeneratedBy.proj_refl]
  rfl

variable {F : Type} [Field F] [Algebra F ℂ] (c : Coordinates K I F)
variable (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra F R]

lemma locus_subset_range :
    c.locus X ⊆ Set.range (evalGenerator (X := X) (d := .betti K I) (c := c)) := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨(X.Principal.coordinateComparison c).comp (ofGroup X ⟨g,hg⟩), ?_⟩
  change c.frame X * (ofGroup X ⟨g,hg⟩).evalGenerator = _
  rw [evalGenerator_ofGroup]

lemma range_evalGenerator :
    Set.range (evalGenerator (X := X) (d := .betti K I) (c := c)) =
      modelPoints F (c.locus X) R := by
  apply Set.Subset.antisymm
  · rintro _ ⟨τ, rfl⟩
    exact atObj_mem_modelPoints X.tensorClosed_principal τ X.principal_self
  intro g hg
  have : CharZero F := CharZero.of_module ℂ
  obtain ⟨P,_,_,p,f,φ,hf,hφ,he⟩ :=
    modelPoints.exists_cover (⟨g,hg⟩ : modelPoints F (c.locus X) R)
  let := Algebra.compHom P (algebraMap ℚ F)
  obtain ⟨σ,hσ⟩ :=
    mem_range_evalGenerator_of_forall (X := X) (d := .betti K I) (c := c) φ he p.val (by
      intro z
      change (modelPoints.post (φ z) p).val ∈ _
      rw [hφ]
      exact locus_subset_range X c z.property)
  exact ⟨σ.post f,
    (congrArg (GeneralLinearGroup.map f.toRingHom) hσ).trans (congrArg Subtype.val hf)⟩

lemma range_evalGenerator_betti (R : Type*) [CommRing R] [Algebra ℚ R] :
    Set.range (evalGenerator : X.Principal.BettiAut R → _) = modelPoints ℚ X.group R := by
  rw [range_evalGenerator, Coordinates.betti_locus]

lemma range_evalGenerator_comparison (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra K R] :
    Set.range (evalGenerator : X.Principal.ComparisonIso R → _) = modelPoints K X.torsor R := by
  rw [range_evalGenerator, Coordinates.deRham_locus]

lemma range_evalGenerator_betti_complex :
    Set.range (evalGenerator : X.Principal.BettiAut ℂ → _) = X.group := by
  rw [range_evalGenerator_betti, X.zClosed_group.modelPoints_complex X.definedOver_group]

lemma range_evalGenerator_complex :
    Set.range (evalGenerator (X := X) (d := .betti K I) (c := c)) = c.locus X := by
  refine Set.Subset.antisymm ?_ (locus_subset_range X c)
  rintro _ ⟨τ, rfl⟩
  refine ⟨(c.frame X)⁻¹ * τ.evalGenerator, ?_, mul_inv_cancel_left ..⟩
  rw [← range_evalGenerator_betti_complex]
  exact ⟨(X.Principal.coordinateComparison c).symm.comp τ, rfl⟩

lemma range_evalGenerator_comparison_complex :
    Set.range (evalGenerator : X.Principal.ComparisonIso ℂ → _) = X.torsor := by
  rw [range_evalGenerator_complex, Coordinates.deRham_locus]

/-- Comparison family from a torsor point. -/
def ofTorsor (q : X.torsor) : X.Principal.ComparisonIso ℂ :=
  X.Principal.comparisonIso.comp (ofGroup X ⟨_, q.property⟩)

lemma evalGenerator_ofTorsor (q : X.torsor) : (ofTorsor X q).evalGenerator = q.val := by
  change X.P * (ofGroup X ⟨_, q.property⟩).evalGenerator = _
  rw [evalGenerator_ofGroup]
  exact mul_inv_cancel_left ..

lemma atObj_ofTorsor (q : X.torsor) (Y : RSys K I m) (hy : Y.GeneratedBy X) :
    (ofTorsor X q).atObj Y hy = (hy.projTorsor q).val := rfl

/-- Identification with points of the model. -/
def evalEquiv :
    X.Principal.TensorIso (.betti K I) c R ≃ modelPoints F (c.locus X) R :=
  (Equiv.ofInjective _ (injective_evalGenerator X)).trans (Set.equivOfEq (range_evalGenerator X c R))

@[simp]
lemma evalEquiv_val (τ : X.Principal.TensorIso (.betti K I) c R) :
    (evalEquiv X c R τ).val = τ.evalGenerator := rfl

lemma evalEquiv_post [Algebra ℚ F] {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra F S]
    (τ : X.Principal.TensorIso (.betti K I) c R) (φ : R →ₐ[F] S) :
    evalEquiv X c S (τ.post φ) = modelPoints.post φ (evalEquiv X c R τ) := rfl

end Pred.TensorIso

variable {F : Type} [Field F] [Algebra F ℂ] (c : Coordinates K I F)

lemma Coordinates.zClosureOver_locus :
    zClosureOver F (c.locus X) = c.locus X := by
  rw [← modelPoints_complex, ← Pred.TensorIso.range_evalGenerator,
    Pred.TensorIso.range_evalGenerator_complex]

lemma Coordinates.definedOver_locus : DefinedOver F (c.locus X) := by
  rw [← c.zClosureOver_locus X]
  apply definedOver_zClosureOver

end OAI.NumberTheory.Transcendence.Groups.RSys
