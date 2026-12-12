module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk

/-! # Pullback of horizontal comparisons along change of coefficient field -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter _root_.Topology KaehlerDifferential

variable (E : Type*) [Field E] [Algebra E ℂ] {K : Type*} [Field K] [Algebra K ℂ]
  [Algebra E K] [IsScalarTower E K ℂ]
  (A : Type*) [CommRing A] [Algebra E A]
  {B : Type*} [CommRing B] [Algebra E B] [Algebra K B] [Algebra A B]
  [IsScalarTower E A B] [IsScalarTower E K B]

/-- Pull an analytic disk back through a tower of coordinate algebras. -/
def AnalyticDisk.baseChange (γ : AnalyticDisk K B) : AnalyticDisk E A :=
  ⟨fun z => ((γ.point z).restrictScalars E).comp (IsScalarTower.toAlgHom E A B),
    fun a => γ.analytic (algebraMap A B a)⟩

theorem AnalyticDisk.contractDifferential_baseChange (γ : AnalyticDisk K B)
    (u : Ω[A⁄E]) :
    γ.contractDifferential (KaehlerDifferential.map E K A B u) =
      (γ.baseChange E A).contractDifferential u := by
  have hu : u ∈ Submodule.span A (range (D E A)) := by rw [span_range_derivation]; trivial
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    rw [map_D, contractDifferential_D, contractDifferential_D]
    rfl
  | zero => rw [_root_.map_zero, _root_.map_zero, _root_.map_zero]
  | add _ _ _ _ h h' => rw [map_add, map_add, map_add, h, h']
  | smul a v _ h =>
    rw [map_smul, ← algebraMap_smul B a, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h]
    rfl

variable {E A}

theorem AnalyticDisk.matrixContract_baseChange {m n : Type*} (γ : AnalyticDisk K B)
    (M : Matrix m n Ω[A⁄E]) :
    (M.map (KaehlerDifferential.map E K A B)).map γ.contractDifferential =
      M.map (γ.baseChange E A).contractDifferential := by
  ext
  exact γ.contractDifferential_baseChange ..

/-- Pulling back the connection preserves horizontality for analytic disks. -/
theorem IsHorizontalOnDisks.baseChange {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {n : Type*} [Fintype n] {M : Matrix n n Ω[A⁄E]}
    {x : S → AffineComplexPoint E A} {C : S → Matrix n n ℂ}
    (h : IsHorizontalOnDisks x C M)
    {y : T → AffineComplexPoint K B} {f : T → S} (hf : Continuous f)
    (e : ∀ t a, y t (algebraMap A B a) = x (f t) a) :
    IsHorizontalOnDisks y (C ∘ f) (M.map (KaehlerDifferential.map E K A B)) := by
  intro γ t ht eq i j
  rw [γ.matrixContract_baseChange M]
  refine h _ (f ∘ t) (hf.continuousAt.comp ht) ?_ i j
  filter_upwards [eq] with z hz
  refine AlgHom.ext fun a => ?_
  change x (f (t z)) a = γ.point z (algebraMap A B a)
  rw [← hz, e]

end OAI.NumberTheory.Transcendence.IteratedPeriods
