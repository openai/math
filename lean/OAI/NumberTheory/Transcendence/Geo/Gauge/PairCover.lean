module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Zigzag
public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis

/-! # Cell systems from affine pair systems
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

open Matrix

namespace OAI.NumberTheory.Transcendence
open Groups

namespace Groups.RSys.Pred
variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- Closed under subquotients and finite sums, containing the unit. -/
structure SumClosed (P : RSys.Pred K I) : Prop where
  unit : P (RSys.unit _ _)
  sum {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : RSys K I m} {Y : RSys K I n} : P X → P Y → P (X.sum Y)
  subquot {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : RSys K I m} {Y : RSys K I n} : X.Subquotient Y → P Y → P X

variable {P : RSys.Pred K I}
  {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}

private def liftable (P : RSys.Pred K I) (X : RSys K I n) (m : Matrix n n ℂ) : Prop :=
  ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : RSys K I k), ∃ f g,
    P Y ∧ X.IsHom Y f ∧ Y.IsHom X g ∧ g * f = m

private lemma SumClosed.of_sum_one (hp : P.SumClosed)
    {ι : Type*} [Fintype ι] (m : ι → Matrix n n ℂ) (he : ∑ i, m i = 1)
    (hl : ∀ i, liftable P X (m i)) : P X := by
  have l : liftable P X 1 := by
    rw [← he]
    apply Finset.sum_induction
    · rintro _ _ ⟨_,_,_,_,_,_,hy,hf,hg,rfl⟩ ⟨_,_,_,_,_,_,hy',hf',hg',rfl⟩
      exact ⟨_,inferInstance,inferInstance,_,_,_,hp.sum hy hy',hf.fromRows hf',hg.fromCols hg',
        fromCols_mul_fromRows ..⟩
    · exact ⟨_,inferInstance,inferInstance,_,_,_,hp.unit,isHom_zero ..,isHom_zero ..,
        Matrix.zero_mul _⟩
    · exact fun i _ => hl i
  obtain ⟨_,_,_,_,f,g,hy,hf,_,e⟩ := l
  exact hp.subquot (.of_mono hf (Function.LeftInverse.injective
    (g := g.mulVec) (fun v => by rw [mulVec_mulVec,e,one_mulVec]))) hy

end Groups.RSys.Pred
namespace Cell

variable {K : Type} [Field K] (s : K →+* ℂ)

variable {n : Type} [DecidableEq n] [Fintype n]

lemma pullMat_sum_one {X : Cell (SchFT K)} {ι : Type*} [Fintype ι] (f : ι → (X ⟶ X))
    {i : ℤ} (a : X.BBasis s i n) (hf : ∑ j, f j = 𝟙 _) :
    ∑ j, pullMat s (f j) a a = 1 := by
  unfold pullMat pullB LinearMap.toMatrixOver
  have sm (m : ι → Matrix n n ℚ) :
      (∑ j, (m j).map (algebraMap ℚ ℂ)) = (∑ j, m j).map (algebraMap ℚ ℂ) := by
    ext; simp [Matrix.sum_apply]
  rw [sm, ← map_sum, ← pullS_sum, hf, pullS_id]
  exact LinearMap.toMatrixOver_id _ _

variable [HBFinite]

lemma subquotient_gsys_cone {X Y Z : Cell (SchFT K)} (g : Y ⟶ X) (f : X ⟶ Z)
    {i : ℤ}
    (hi : Function.Injective (pullS (SFT.anFunctor (Sp.pt s)) ℚ i f))
    (hz : pullS (SFT.anFunctor (Sp.pt s)) ℚ i (g ≫ f) = 0)
    {m : Type} [DecidableEq m] [Fintype m] (a : Z.BBasis s i n) (b : (cone g).BBasis s i m) :
    (Z.gsys s i a).Subquotient ((cone g).gsys s i b) := by
  refine .of_zigzag_linear (isHom_gsys_pull s f a (X.finBBasis s i))
    (isHom_gsys_pull s (inCone g) b _) (isHom_gsys_pull s (𝟙 _) b b) ?_ ?_
  · rw [pullS_comp] at hz
    intro v
    exact ((exact_pullS_pullS (SFT.anFunctor (Sp.pt s)) ℚ g i _).mp
      (DFunLike.congr_fun hz v)).imp (fun _ e => e.symm)
  · unfold pullB
    rw [pullS_id]
    rintro v u e (h : u = 0)
    exact hi (by rw [e,h,map_zero,map_zero])

lemma gsys_of_pair [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (cover : TopAffine.CellCover) {P : RSys.Pred ⊤ (Gauge s)} (hp : P.SumClosed)
    (pairwise : ∀ {A B : SchFT K} [IsAffine A.X] (f : B ⟶ A)
        [IsClosedImmersion f.hom] (j : ℤ), P ((pair f).gsys s j ((pair f).finBBasis s j)))
    (Z : Cell (SchFT K)) (i : ℤ) (a : Z.BBasis s i n) :
    P (Z.gsys s i a) := by
  obtain ⟨X,f,Y,_,_,hi,_,hz,h⟩ := cover s Z i
  let b := (cone Y.incl).finBBasis s i
  apply hp.subquot (subquotient_gsys_cone s Y.incl f hi hz a b)
  apply hp.of_sum_one _ (pullMat_sum_one s _ b h.sum_id)
  intro j
  let C := pair (Y.f j)
  let d := X.deg j
  let c := (C.shift d).finBBasis s i
  refine ⟨_,inferInstance,inferInstance,_,_,_,?_,isHom_gsys_pull s (h.inj j) b c,
    isHom_gsys_pull s (h.proj j) c b,?_⟩
  · refine hp.subquot (.of_mono (isHom_gsys_shift s (show d + (i-d) = i by omega) c _)
      ((LinearMap.injective_toMatrixOver_mulVec ..).mpr (LinearEquiv.injective _)))
      (pairwise (Y.f j) (i-d))
  · unfold pullMat pullB
    rw [pullS_comp, ← LinearMap.toMatrixOver_comp]

end Cell
end OAI.NumberTheory.Transcendence
