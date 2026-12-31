module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ArchProof
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt.Contact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC

/-!
# Trace comparison: Betti conjugation

Use the étale comparison with Betti, including its compatibility
with pull by maps over the conjugation automorphism.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands
open AlgebraicGeometry.Langlands.EtaleTheory AlgebraicGeometry.Langlands.Betti _root_.CategoryTheory Langlands.AG Space _root_.NumberField Langlands.NumberField

attribute [local instance] etaleCohomology


variable {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime]

private lemma conjugation (v : InfinitePlace F) (h : absDegree v.Comp = 1) :
    ∃ r : AlgClosure F →+* ℂ, r.comp (algebraMap F _) = B.η v ∧
      ∀ x, r (v.galConj x) = starRingEnd ℂ (r x) := by
  refine ⟨(archAlgEquiv v.Comp).toRingHom.comp v.loc.bar, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, ClosureHom.commutes]
    exact archAlgEquiv_algebraMap _ _
  · intro x
    simp only [RingHom.comp_apply, InfinitePlace.galConj, ClosureHom.bar_galMap]
    exact AbsGal.archAlgEquiv_archConj h _

open Cohomology
variable [Concrete] [FiniteDimensionality] [Var.GeometricBC]

private lemma raw_trace [Algebra ℚ_[p] ℂ]
    (X : Var F) (m : ℕ) (f : End X.obj)
    (v : InfinitePlace F) (h : absDegree v.Comp = 1)
    (w : Mu.Wheel (spec ℂ) p) (η : Z.Map (Bt.adic w) Bt.theory)
    (c : Bt.Contact η) (bij : Z.Bijective η) :
    algebraMap ℚ_[p] ℂ (LinearMap.trace _ _ (X.rawMap p m f * (X.raw p m).ρ v.galConj)) =
    LinearMap.trace ℂ _ (B.pull X m (B.η v) f ∘ₗ B.bar X m (B.real v h)) := by
  obtain ⟨r,hr,hσ⟩ := conjugation v h
  let Y := B.fiber X (B.η v)
  let b : X.BaseOver (B.η v) Y := ⟨_, pb.isPullback ..⟩
  obtain ⟨e,hf,hg⟩ := b.identify p m r hr
  let a := B.endo X (B.η v) f
  have af : b.lift f = a :=
    Over.OverMorphism.ext (b.sq.hom_ext (b.lift_top f)
      ((Over.w _).trans (Over.w a).symm))
  have m₁ : Matches e (X.rawMap p m f) (act p m a.left) := by rw [← af]; exact hf f
  let g := B.conjugate X (B.real v h)
  have m₂ : Matches e ((X.raw p m).ρ v.galConj) (act p m g) :=
    hg _ _ hσ g rfl (B.anti ..)
  have hy := HTheory.sp_var Y
  let t := LinearEquiv.ofBijective _ (bij hy m)
  have u₁ : Matches t ((act p m a.left).baseChange ℂ) (B.pull X m (B.η v) f) :=
    fun x => c.natural hy hy a x
  have u₂ : Matches t ((act p m g).baseChange ℂ) (B.bar X m (B.real v h)) :=
    fun x => c.anti hy hy (B.anti ..) x
  rw [← LinearMap.trace_baseChange, LinearMap.baseChange_mul]
  exact (((m₁.base ℂ).trans u₁).mul ((m₂.base ℂ).trans u₂)).trace

theorem barComparison
    (comp : ∀ {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] ℂ]
      (w : Mu.Wheel (spec ℂ) p), ∃ η : Z.Map (Bt.adic w) Bt.theory, Bt.Contact η ∧ Z.Bijective η) :
    BarComparison where
  trace {F} _ _ X m {p} _ ι v h f := by
    let := (ι.toRingHom.comp (algebraMap ℚ_[p] (QpBar p))).toAlgebra
    obtain ⟨w⟩ : Nonempty (Mu.Wheel (spec ℂ) p) := Mu.Wheel.nonempty (NeZero.ne _)
    obtain ⟨η,c,b⟩ := comp w
    rw [← raw_trace X m f v h w η c b]
    change _ = ι (algebraMap ℚ_[p] _ _)
    rw [← LinearMap.trace_baseChange, LinearMap.baseChange_mul]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
