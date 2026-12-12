module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InducedLattices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
public import OAI.NumberTheory.Transcendence.Groups.VecSpan

/-!
# Complex germ bridge for coordinate maps on induced lattices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix

open ArithmeticOrbits Groups

variable {Ω I J : Type} {u : Ultrafilter Ω} {K : LogScale u}

lemma small_flicker {R : Type*} [Norm R] {M : Ω → Matrix I J R} :
    K.log.All .sub (matrixGerm u M) ↔ SubpowerNormMatrix u K.height M :=
  forall₂_congr fun i j => K.sub_log (fun ω => M ω i j)

abbrev asComplex (A : Matrix I J ℤ) : Matrix I J ℂ := A.map (Int.castRingHom ℂ)

lemma lit_flicker (M : Ω → Matrix I J ℤ) :
    complexGermMatrix (matrixGerm u M) = matrixGerm u (fun ω => asComplex (M ω)) := rfl

lemma asRat_complex (M : Matrix I J ℤ) :
    (asRat M).map (algebraMap ℚ ℂ) = asComplex M := by
  ext; simp [asRat,asComplex]

/-- Complexification along the ultrafilter. -/
def complexSpanGerm (u : Ultrafilter Ω) (V : Ω → Submodule ℚ (I → ℚ)) :=
  fuseSpace u (fun ω => vecSpan (algebraMap ℚ ℂ) (V ω))

variable [Fintype I]

lemma vecSpan_std {R S : Type} [Field R] [Field S]
    (σ : R →+* S) (d : I → ℤ) (p : ℤ) :
    vecSpan σ (std d p) = std d p := by
  classical
  rw [(Shows.one (R := R)).span p, vecSpan_span_range, (Shows.one (R := S)).span p]
  congr 2
  ext i j
  simp [vecMap_apply,col_apply,Matrix.one_apply]

lemma flint_std (d : I → ℤ) (p : ℤ) :
    complexSpanGerm u (fun _ => std d p) = std d p := by
  simp only [complexSpanGerm,vecSpan_std]
  exact congrFun (fuse_std _ _) p

lemma flint_eq {V W : Ω → Submodule ℚ (I → ℚ)} :
    complexSpanGerm u V = complexSpanGerm u W ↔ ∀ᶠ ω in u, V ω = W ω := by
  simp only [complexSpanGerm, fuseSpace_eq,EventuallyEq,(vecSpan_injective _).eq_iff]

variable [Fintype J]
  {w : I → ℤ} {v : J → ℤ} {V : Ω → Submodule ℚ (I → ℚ)}
  {M : Ω → Matrix I J ℤ} {P : Ω → Matrix J I ℤ}

lemma flint_comap :
    complexSpanGerm u (fun ω => (V ω).comap (asRat (M ω)).mulVecLin) =
      (complexSpanGerm u V).comap (complexGermMatrix (matrixGerm u M)).mulVecLin := by
  simp only [complexSpanGerm,vecSpan_comap,asRat_complex,fuseSpace_comap,lit_flicker]

lemma flint_map :
    complexSpanGerm u (fun ω => (V ω).map (asRat (P ω)).mulVecLin) =
      (complexSpanGerm u V).map (complexGermMatrix (matrixGerm u P)).mulVecLin := by
  simp only [complexSpanGerm,vecSpan_map,asRat_complex,fuseSpace_map,lit_flicker]

lemma Bobbin.into (h : Bobbin K w V v M) : Into K v w (matrixGerm u M) where
  small := small_flicker.mpr h.small
  wt := by
    funext p
    simp only [pull]
    rw [← flint_std (-w), ← flint_comap, ← flint_std (-v), flint_eq]
    exact h.wt.mono fun ω e => congrFun e p

lemma Bobbin.range_lit (h : Bobbin K w V v M) :
    LinearMap.range (complexGermMatrix (matrixGerm u M)).mulVecLin = complexSpanGerm u V := by
  rw [← flint_eq.mpr h.range]
  simp only [complexSpanGerm,vecSpan_range,asRat_complex,fuseSpace_range,lit_flicker]

variable [DecidableEq J]

lemma Shuttle.outOf (h : Shuttle K w V v P) (sew : InducedLatticeBounds K) (hv : SubpowerHeightSpace u K.height V) :
    OutOf K w v (matrixGerm u P) where
  small := small_flicker.mpr (sew.smallOut hv h)
  wt := by
    funext p
    simp only [push]
    rw [← flint_std (-w), ← flint_map, ← flint_std (-v), flint_eq]
    exact h.wt.mono fun ω e => congrFun e p

lemma Shuttle.ker_lit (h : Shuttle K w V v P) :
    LinearMap.ker (complexGermMatrix (matrixGerm u P)).mulVecLin = complexSpanGerm u V := by
  rw [← flint_eq.mpr h.ker]
  simp only [complexSpanGerm,vecSpan_ker,asRat_complex,fuseSpace_ker,lit_flicker]

lemma views_fuse {R : Type*} [Field R]
    {A : Ω → Matrix I I R} {U : Ω → Submodule R (I → R)} :
    Views (matrixGerm u A) (fuseSpace u U) ↔ ∀ᶠ ω in u, Views (A ω) (U ω) := by
  classical
  unfold Views
  rw [Ultrafilter.eventually_exists_iff]
  refine exists_congr fun s => ?_
  have e :
      fuseSpace u (fun ω => Submodule.span R ((A ω).col '' s)) =
        Submodule.span _ ((matrixGerm u A).col '' s) := by
    simp only [Set.image_eq_range, fuseSpace_span]
    rfl
  rw [← e,fuseSpace_eq]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
