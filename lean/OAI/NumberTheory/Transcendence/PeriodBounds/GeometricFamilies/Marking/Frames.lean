module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Period

/-!
# Matching the fiber MHS and periods to Frames

Building on `CohomologyFiberLaws.Readings` (see also `FitsPeriod.frames` there).
Adapts `GeometricFamilies.Tagging` and especially
`GeometricFamilies.SpindleProof` (`framesAt`).
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open AlgebraicGeometry Cell Groups Matrix Module

variable {A k : Type} [CommRing A] [Field k]
  {X : Cell (SchFT A)} {Y : Cell (SchFT k)} {i : ℤ}
  {t : k →+* ℂ} {pt : (Sp A).pt ℂ} {σ : A →+* k}
  {n : Type} [DecidableEq n] [Fintype n]
  {b : Basis n ℚ (X.HB pt ℚ i)}
  {u : Along Y X (Sp.map σ)}

lemma FitsMHS.frames [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed] {M : MHS n}
    (h : FitsMHS pt b M)
    (hu : u.IsCart) (e : (Sp.map σ).pt (Sp.pt t) = pt)
    (r : Y.Frames t i n)
    (hb : ∀ j, u.pullB ℚ i e (b j) = r.b j) :
    M = r.mhs := by
  have g : ((u.pullB ℂ i e).comp (betti b)) = r.B :=
    LinearMap.ext (betti_along e hb)
  have a := h t u e hu
  rw [g] at a
  exact MHS.ext (funext a.1) (funext a.2)

lemma FitsPeriod.exists_frames [HBFinite] [Frames.PeriodBC]
    {d : n → X.HN i} {P : GL n ℂ}
    (h : FitsPeriod pt b d P)
    (hu : u.IsCart) (e : (Sp.map σ).pt (Sp.pt t) = pt) :
    ∃ r : Y.Frames t i n, (∀ j, u.pullB ℚ i e (b j) = r.b j) ∧
      (∀ j, Y.fromN i (u.pullN i (d j)) = r.d j) ∧ P = r.period⁻¹ := by
  let c := b.map (hu.pullBEquiv ℚ i e)
  let y j := Y.fromN i (u.pullN i (d j))
  have hb j : u.pullB ℚ i e (b j) = c j := (b.map_apply (hu.pullBEquiv ℚ i e) j).symm
  have ex : Expresses P.val (Y.period t i ∘ y) (Y.castB _ i ℚ ℂ ∘ c) :=
    ⟨fun j => ((betti_along e hb _).symm.trans (h t u e hu j)).symm⟩
  obtain ⟨d',g⟩ := FormsBasis.of_map_bc_field (x := y) (Frames.PeriodBC.bc _ t _)
    (ex.formsBasis (cast_basis c))
  let r : Y.Frames t i n := { b := c, d := d' }
  exact ⟨r, hb, congrFun g.symm, h.frames hu e r hb (congrFun g.symm)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
