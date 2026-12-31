module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.FrameRank
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.CliffordRank
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Tensor
import OAI.NumberTheory.Langlands.FourierMeasure
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.MatLie.Banach
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.Analysis.Langlands.Integral

/-!
# Finite-place angular equation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof

open Analysis.Langlands MeasureTheory.Langlands
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nontrivial V] {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)} {d : UDual G → ℝ}
open scoped Frobenius
open _root_.MeasureTheory


/-- The positive exponent obstructs invariant vectors even for the directions
where angular motion is taking place. -/
private theorem obstr (X : UDual G) (d : ℝ) (hd : 0 < d) (h : SquareLaw J X d)
    (A : Matrix (Fin X.dim) (Fin X.dim) ℂ)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G))
    (ha : ∀ i, J (b i) ≠ 0 → ∀ t : ℝ, X.ρ (exp (t • b i)) * A = A) :
    A = 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have h0 : -(d*(d+1)) * ‖v‖^2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  apply (smul_eq_zero_iff_right h0).mp
  calc
    _ = ((-(d*(d+1)) * ‖v‖^2) • 1) * A := by rw [smul_mul_assoc, one_mul]
    _ = 0 := by
      rw [← h b v, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hz : J (b j) = 0
      · simp [hz]
      rw [smul_mul_assoc, mul_assoc, show X.diff (b j) * A = 0 from ?_, mul_zero, smul_zero]
      have der : HasDerivAt (fun t : ℝ => X.urep.ρ (exp (t • b j))) (X.diff (b j)) 0 := by
        simp only [URep.ρ_exp, map_smul]
        exact MatLie.hasDerivAt_curve _
      exact (der.mul_const A).unique (by
        change HasDerivAt (fun t => X.ρ (exp (t • b j)) * A) _ _
        simp_rw [ha j hz]
        exact hasDerivAt_const _ _)

private theorem cover (hs : ∀ X, SquareLaw J X (d X))
    (hp : ∀ X : UDual G, (∃ g, X.ρ g ≠ 1) → 0 < d X) (q : SU2 →ₜ* G)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G))
    (hc : ∀ i, J (b i) ≠ 0 → ∃ x, LieAlg.map q x = b i) :
    Function.Surjective q := by
  borelize G
  intro g
  have cq : Continuous q := map_continuous q
  have hm : Continuous (fun u => g * q u) := (continuous_const (y := g)).mul cq
  let μ := haarProb SU2
  have h : μ.map (fun u => g * q u) = μ.map q := by
    apply measure_ext_of_integral_ρ
    intro X
    have c : Continuous X.ρ := X.urep.continuous_ρ
    rw [integral_map hm.measurable.aemeasurable c.aestronglyMeasurable,
      integral_map cq.measurable.aemeasurable c.aestronglyMeasurable]
    simp_rw [map_mul]
    have hi : Integrable (fun u => X.ρ (q u)) μ :=
      (c.comp cq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_matrix_mul_left hi]
    by_cases hx : X.ρ g = 1
    · rw [hx, one_mul]
    · have h0 : ∫ u, X.ρ (q u) ∂μ = 0 := by
        refine obstr X _ (hp X ⟨_,hx⟩) (hs X) _ b fun i hne t => ?_
        obtain ⟨x,hx⟩ := hc i hne
        rw [← hx, ← map_smul, exp_map, ← integral_matrix_mul_left hi]
        simp_rw [← map_mul]
        exact integral_mul_left_eq_self (fun u => X.ρ (q u)) _
      rw [h0, mul_zero]
  by_contra hn
  have ho := (isCompact_range cq).isClosed.isOpen_compl
  have hh := congrArg (fun ν : Measure G => ν (Set.range q)ᶜ) h
  rw [Measure.map_apply hm.measurable ho.measurableSet,
    Measure.map_apply cq.measurable ho.measurableSet, Set.preimage_compl (f := q),
    Set.preimage_range, Set.compl_univ, measure_empty] at hh
  exact ((ho.preimage hm).measure_pos μ ⟨1, by simpa [Set.mem_range] using hn⟩).ne' hh

private theorem degenerate (hJ : J = 0) (X : UDual G) (d : ℝ) (hd : 0 ≤ d)
    (hp : (∃ g, X.ρ g ≠ 1) → 0 < d) (hs : SquareLaw J X d) :
    d = (X.dim - 1 : ℝ) / 2 := by
  classical
  borelize G
  have hf : ¬0 < d := by
    intro h
    have : Nonempty (Fin X.dim) := ⟨⟨0,X.dim_pos⟩⟩
    exact one_ne_zero (obstr X _ h hs 1 (stdOrthonormalBasis ℝ _) (by simp [hJ]))
  have ch (g : G) : X.char g = X.dim := by
    have : X.ρ g = 1 := by_contra fun h => hf (hp ⟨_,h⟩)
    change (X.ρ g).trace = _
    simp [this]
  have hc := X.char_orthonormal X
  simp [ch] at hc
  have : X.dim * (X.dim : ℝ) = 1 := by exact_mod_cast hc
  have : (1 : ℝ) ≤ X.dim := by exact_mod_cast X.dim_pos
  nlinarith

end AngleProof
open AngleProof

theorem angularFinite : AngularFinite := by
  intro G V _ _ _ _ _ _ _ J d h hs hd hp
  by_cases hn : J = 0
  · exact ⟨⟨1, cover hs hp 1 (stdOrthonormalBasis ℝ _) (by simp [hn])⟩,
      fun X => degenerate hn X _ (hd X) (hp X) (hs X)⟩
  have hc := clifford h hs
  obtain ⟨F⟩ := exists_frame h hn (rank_le h hc)
  obtain ⟨q,hq⟩ := F.integrates h hn
  have sur : Function.Surjective q := by
    apply cover hs hp q F.b
    rintro (i|j) hz
    · refine ⟨(2 / F.c)⁻¹ • SU2.axis (SU2.tri i), ?_⟩
      rw [map_smul, hq, inv_smul_smul₀ (div_ne_zero (by norm_num) (F.c_ne h hn))]
    · exact (hz (F.extra_zero j)).elim
  exact ⟨⟨q,sur⟩, fun X => F.exponent h hn hc q hq sur X _ (hd X) (hs X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
