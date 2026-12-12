module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonAtlas
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.Analysis.Nash.GaloisOrbit

/-!
# Comparison germs of framed cohomology families

Base change to a field containing the coordinates produces conjugate
geometric realizations. On an analytic patch their comparison matrices
give a germ interpolating the nearby embeddings of that field.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis.Nash Groups MumfordTate Filter AlgebraicGeometry

namespace RationalPrincipalOpen

lemma evaluate_mem_field {ι : Type} (B : RationalPrincipalOpen ι)
    {K : IntermediateField ℚ ℂ} {x : B.domain}
    (hx : ∀ i, x.val i ∈ K) (r) : B.evaluate x r ∈ K := by
  refine (Fields.fixed_iff_mem K _).mp fun σ => ?_
  have h : σ.toRingEquiv.toRingHom.comp (B.evaluate x) = B.evaluate x := by
    refine B.hom_ext _ _ fun i => ?_
    rw [RingHom.comp_apply, B.evaluate_coordinate]
    exact σ.commutes ⟨_,hx i⟩
  exact DFunLike.congr_fun h r

end RationalPrincipalOpen

variable {ι : Type} {K L : IntermediateField ℚ ℂ} {σ : GalC}

/-- Put a pair of points over matched embeddings. -/
lemma RationalPrincipalOpen.exists_common_evaluation (B : RationalPrincipalOpen ι) {x y : B.domain} (hx : ∀ i, x.val i ∈ K)
    (he : y.val = σ ∘ x.val) :
    ∃ φ : B.R →+* K, (algebraMap K ℂ).comp φ = B.evaluate x ∧
      (σ.toRingHom.comp (algebraMap K ℂ)).comp φ = B.evaluate y := by
  refine ⟨(B.evaluate x).codRestrict K (B.evaluate_mem_field hx), rfl, B.hom_ext _ _ fun i => ?_⟩
  change σ (B.evaluate x (B.coordinate i)) = _
  rw [B.evaluate_coordinate, B.evaluate_coordinate, he]
  rfl

namespace CohomologyFamily

variable [Fintype ι] {B : RationalPrincipalOpen ι} {n : Type} [DecidableEq n] [Fintype n]

section
variable (F : CohomologyFamily B) (cal : FamilyCalibration) (e : F.Frame n)
variable {x y : B.domain} (b : F.Mark n x) (b' : F.Mark n y)
include cal

lemma exists_cell_frames {k : Type} [Field k] {s t : k →+* ℂ} {φ : B.R →+* k}
    (hx : s.comp φ = B.evaluate x) (hy : t.comp φ = B.evaluate y) :
    ∃ (Z : Cell (SchFT k)) (r : Z.Frames s F.d n) (q : Z.Frames t F.d n),
      r.d = q.d ∧ r.arch ⊤ = F.realization e b ∧ q.arch ⊤ = F.realization e b' := by
  have w := (cal F).well n
  have hf := F.cell.isCart_bc (Sp.map φ)
  obtain ⟨r, hr⟩ := w.exists_reads _ hf hx e b
  obtain ⟨q, hq⟩ := w.exists_reads _ hf hy e b'
  exact ⟨_, r, q, DFunLike.ext _ _ fun i => (hr.d i).trans (hq.d i).symm,
    w.arch hf hr, w.arch hf hq⟩

theorem realization_conjugate (hx : ∀ i, x.val i ∈ K) (hf : ConjugateField σ K L)
    (he : y.val = σ ∘ x.val) :
    IsConjugateRealization σ ((F.realization e b).restrict K id) ((F.realization e b').restrict L id) := by
  obtain ⟨_, hx, hy⟩ := B.exists_common_evaluation hx he
  obtain ⟨_, r, q, ed, ex, ey⟩ := F.exists_cell_frames cal e b b' hx hy
  rw [← ex, ← ey]
  exact IsConjugateRealization.cell hf r q .val rfl ed

theorem realization_geometric (hx : ∀ i, x.val i ∈ K) :
    GeometricSystem K ((F.realization e b).restrict K id) :=
  (F.realization_conjugate (σ := 1) (L := K) cal e b b hx (fun _ => .rfl) rfl).fst

end

open Topology in
theorem Patch.comparisonGerm {F : CohomologyFamily B} {U : Set (ι → ℂ)} (p : F.Patch n U)
    (cal : FamilyCalibration) (v : FamilyVariation) (e : F.Frame n) (x : U) :
    ComparisonGerm x.val ((F.realization e (p.b x)).restrict _ id) (fun y => ((p.comparisonFamily e).comparison y).val) := by
  have hx := apply_mem_aclQ x.val
  have h := tendsto_galNear_aclQ x.val
  refine ⟨F.realization_geometric cal e _ hx, ((v F n).frame e).analytic p _ x.property,
    congrArg Units.val (p.comparisonFamily_comparison e x), ?_⟩
  filter_upwards [h.eventually (p.isOpen.eventually_mem x.property)] with σ hσ
  exact ⟨_, F.realization_conjugate cal e _ (p.b ⟨_, hσ⟩) hx (conjugateField_parameterField σ x.val) rfl,
    congrArg Units.val (p.comparisonFamily_comparison e ⟨_, hσ⟩)⟩

end CohomologyFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods
