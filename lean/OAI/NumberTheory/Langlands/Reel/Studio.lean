module

public import OAI.NumberTheory.Langlands.Reel.Cutout
public import OAI.NumberTheory.Langlands.Reel.Viewfinder
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
import OAI.NumberTheory.Langlands.FRep.GeomRes

/-!
# Cutouts are available
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open RepresentationTheory.Langlands
open _root_.Filter
variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {ℓ : ℕ} [Fact ℓ.Prime] {D : Hub} {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}


/-- Geometric induction. -/
def Studio : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric → (X.galInd e).Geometric

variable {I : Type} [Fintype I] [DecidableEq I]

lemma Captured.cont {m : MatRep (integers D.K) (AbsGal F) I}
    (h : Captured j m) : Continuous m := by
  let M := m.map j.int
  have c : Continuous M := by
    suffices Continuous (M.rep.toMatrix (FRep.ofMatrixBasis M)) by
      rwa [FRep.toMatrix_ofMatrixBasis] at this
    refine continuous_matrix fun i k => ?_
    simp_rw [FRep.toMatrix_apply, LinearMap.toMatrix_apply]
    exact (FRep.Geometric.isContinuous h) _ ((FRep.ofMatrixBasis M).coord i)
  exact continuous_matrix fun i k =>
    j.int_embedding.isInducing.continuous_iff.mpr (c.matrix_elem i k)

abbrev maskHom (e : ClosureHom ℚ F) := (fieldMask.toAbs e).toMulEquiv.toMonoidHom


variable [GeoAPI]

lemma Captured.cutout (st : Studio) (e : ClosureHom ℚ F)
    {m : MatRep (integers D.K) (AbsGal F) I} (h : Captured j m) :
    ∃ a : Cutout (m.comp (maskHom e)), Captured j a.big := by
  classical
  let f := e.galMap.toMonoidHom
  let := Fintype.ofFinite (AbsGal ℚ ⧸ f.range)
  obtain ⟨s,t⟩ := CosetSection.exists_apply_eq (f := f) 1
  have inj : Function.Injective f := e.injective_galMap e.finite
  let a : Cutout (m.comp (maskHom e)) := {
    ix := (AbsGal ℚ ⧸ f.range) × I
    big := m.ind inj s, cut := Prod.mk ↑(1 : AbsGal ℚ)
    mask := fun g => by
      have r : f (maskHom e g) = g := fieldMask.galMap_toAbs ..
      exact r ▸ m.ind_sub inj s t (maskHom e g)
    zero := m.ind_sub_zero inj s
  }
  refine ⟨a,?_⟩
  change ((m.ind inj s).map j.int).rep.Geometric
  rw [MatRep.map_ind]
  exact (MatRep.rep_ind inj s _).geometric_iff.mpr (st e _ h)


variable [StabProjection K] [PrimeDistribution K]

lemma Cutout.quiet {m : MatRep (integers D.K) (fieldMask e) I}
    (a : Cutout m) (h : Captured j a.big) :
    ∀ᶠ p in cofinite, a.filmInk.Quiet K p := by
  let M := a.big.map j.int
  have g : (M.rep.galRes e).Geometric := FRep.Geometric.galRes e h
  filter_upwards [eventually_unram (K := K) e g.finitelyRamified] with p u x hx k hk
  obtain ⟨r,t⟩ := u x hx k hk
  let σ : fieldMask e := ⟨_,r⟩
  change M.rep.ρ (e.galMap (fieldMask.toAbs e σ)) = 1 at t
  rw [fieldMask.galMap_toAbs] at t
  refine ⟨r,?_⟩
  have l : M σ = M 1 := by
    rw [← FRep.toMatrix_ofMatrixBasis M,FRep.toMatrix_apply,FRep.toMatrix_apply,t,map_one M.rep.ρ]
  exact (Matrix.map_injective j.int_injective l).trans (map_one a.big)

end OAI.NumberTheory.Langlands.Reel
