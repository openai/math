module

public import Mathlib.Topology.Algebra.Field
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choosing lifts of a residue p-basis

Over a spherically complete field realizing all radii, best p-monomial
approximations show that lifts of a finite residue p-basis span. In particular
the field and its residue field have the same p-rank.

When a subring realizes all radii and its fractions are dense, denominators
of norm one suffice to represent all residue classes. This lets us choose
p-independent residues and lift bases from that subring.
-/

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

@[expose] public section

namespace OAI.RingTheory.Frobenius

section Spherical

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [SphericallyComplete K] [Fact p.Prime] [CharP K p]
variable {ι : Type*} [Finite ι] {x : ι → K}

/-- A closest p-expansion exists: spherically complete on each coefficient. -/
theorem exists_best_pSum (hx : ∀ i, ‖x i‖ = 1) (h : PMonomialBound p x 1) (a : K) :
    ∃ c, ∀ d, ‖pSum p x c - a‖ ≤ ‖pSum p x d - a‖ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let r (d : (ι → Fin p) → K) := ‖pSum p x d - a‖ ^ ((p : ℝ)⁻¹)
  have best (e) : ∃ z, ∀ d, dist z (d e) ≤ r d := by
    apply SphericallyComplete.exists_dist_le (fun d ↦ d e) r
    intro b d
    dsimp [r]
    rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) (by positivity),
      Real.le_rpow_inv_iff_of_pos dist_nonneg (le_max_of_le_left (norm_nonneg _))
        hp,
      Real.rpow_natCast, dist_eq_norm_sub]
    refine (le_norm_pSum hx h (b - d) e).trans ?_
    rw [pSum_sub]
    refine Ultrametric.trans (le_max_left _ _) ?_
    rw [norm_sub_rev]
    exact le_max_right _ _
  choose c hc using best
  refine ⟨c, fun d ↦ Ultrametric.trans ?_ le_rfl⟩
  rw [← pSum_sub]
  refine norm_pSum_le (fun i ↦ (hx i).le) (norm_nonneg _) (fun e ↦ ?_)
  rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
    hp]
  simpa only [Pi.sub_apply, dist_eq_norm_sub] using hc e d

variable [AllRadii K]

theorem isOrthonormalPBasis_spherical (h : IsPBasis p (fun i ↦ residue (x i))) :
    IsOrthonormalPBasis p x := by
  have hi := h.independent
  have hx := norm_eq_one_of_independent_residues hi
  have hb := pMonomialBound_of_residue hi
  refine ⟨⟨isPIndependent_of_residue hi, ?_⟩, hb, hx⟩
  intro a
  obtain ⟨c, hc⟩ := exists_best_pSum hx hb a
  refine ⟨c, ?_⟩
  by_contra hne
  -- Normalize the remainder.
  let y := pSum p x c - a
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := AllRadii.exists_norm_eq (R := K)
    (‖y‖ ^ ((p : ℝ)⁻¹)) (by positivity)
  have hd : ‖t ^ p‖ = ‖y‖ := by
    rw [norm_pow, ht]
    exact Real.rpow_inv_natCast_pow hy.le (NeZero.ne _)
  have hd0 : t ^ p ≠ 0 := norm_pos_iff.mp (hy.trans_eq hd.symm)
  let z := y / t ^ p
  have hz : ‖z‖ = 1 := by rw [show ‖z‖ = _ from norm_div .., hd, div_self hy.ne']
  -- Approximate it using residue p-expansion.
  obtain ⟨b, hres⟩ := h.surjective_pSum (residue z)
  choose w hw hw' using (fun e ↦ exists_residue (b e))
  have hxl i := (hx i).le
  rw [← funext hw', ← residue_pSum hxl hw] at hres
  have hlt := (residue_eq_residue hz.le (norm_pSum_le_one hxl hw)).mp hres.symm
  apply (hc (c - t • w)).not_gt
  rw [pSum_sub, pSum_smul, sub_right_comm]
  change ‖y - _‖ < ‖y‖
  have eq : y - t ^ p * pSum p x w = t ^ p * (z - pSum p x w) := by
    rw [mul_sub, show t ^ p * z = y from mul_div_cancel₀ _ hd0]
  rw [eq, norm_mul, hd]
  exact mul_lt_of_lt_one_right hy hlt

variable (p K) in
theorem pRank_residue_eq : pRank p (ResidueRing K) = pRank p K := by
  by_cases h : pRank p (ResidueRing K) = ⊤
  · exact le_antisymm (pRank_residue_le p K) (by rw [h]; exact le_top)
  obtain ⟨n, y, hy⟩ := exists_isPBasis_of_finite_pRank h
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  rw [hy.pRank_eq, (isOrthonormalPBasis_spherical hy).pBasis.pRank_eq]

theorem exists_isOrthonormalPBasis_spherical {n : ℕ} (h : pRank p K = n) :
    ∃ x : Fin n → K, IsOrthonormalPBasis p x :=
  exists_isOrthonormalPBasis h ((pRank_residue_eq p K).trans h)

end Spherical

/-! ## Subrings with dense fractions -/

variable {Z : Type*} [NormedField Z]

theorem exists_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {x : Z} (hx : x ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ d * x ∈ R := by
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  by_cases hb0 : b = 0
  · exact ⟨1, R.one_mem, norm_one, by simp [hb0]⟩
  have hp := norm_pos_iff.mpr hb0
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := R) _ (inv_pos.mpr hp)
  change ‖(c : Z)‖ = _ at hc
  refine ⟨c * b, R.mul_mem c.property hb, ?_, ?_⟩
  · rw [norm_mul, hc, inv_mul_cancel₀ hp.ne']
  · rw [mul_assoc, mul_div_cancel₀ _ hb0]
    exact R.mul_mem c.property ha

theorem exists_common_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {ι : Type*} [Finite ι] {x : ι → Z} (hx : ∀ i, x i ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ ∀ i, d * x i ∈ R := by
  classical
  choose d hd hd' hm using fun i ↦ exists_norm_one_denominator R hr (hx i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, d i, R.prod_mem (fun _ _ ↦ hd _), ?_, fun i ↦ ?_⟩
  · simp [norm_prod, hd']
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact R.mul_mem (R.prod_mem fun _ _ ↦ hd _) (hm i)

variable [IsUltrametricDist Z] {E k : Subfield Z} {R : Subring Z}

theorem residue_generates
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (F : Subfield (ResidueRing E)) (h : ∀ x : E, ↑x ∈ R → ‖x‖ = 1 → residue x ∈ F) :
    F = ⊤ := by
  refine top_unique ?_
  intro a _
  obtain ⟨x, -, rfl⟩ := exists_residue a
  by_cases hx0 : residue x = 0
  · rw [hx0]
    exact F.zero_mem
  have hx := residue_ne_zero.mp hx0
  let K := Subfield.closure (R : Set Z)
  have hle : K ≤ E := hd ▸ K.le_topologicalClosure
  have hxK : (x : Z) ∈ closure (K : Set Z) := by
    change (x : Z) ∈ K.topologicalClosure
    exact (show K.topologicalClosure = E from hd).symm ▸ x.property
  obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.mp hxK _ zero_lt_one
  let y : E := ⟨z, hle hz⟩
  have hyx : ‖y - x‖ < 1 := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]
    exact hz'
  have hy : ‖y‖ = 1 := (Ultrametric.norm_eq (hyx.trans_eq hx.symm)).trans hx
  rw [← (residue_eq_residue hy.le hx.le).mpr hyx]
  obtain ⟨d, hdR, hd', hdR'⟩ := exists_norm_one_denominator R hr hz
  let b : E := ⟨d, hle (Subfield.subset_closure hdR)⟩
  have hb : ‖b‖ = 1 := hd'
  have hby : residue (b * y) ∈ F := h (b * y) hdR' (by rw [norm_mul, hb, hy, one_mul])
  have hdiv := F.div_mem hby (h b hdR hb)
  rwa [residue_mul hb.le hy.le, mul_div_cancel_left₀ _ (residue_ne_zero.mpr hb)] at hdiv

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

/-- If a subring with all radii has dense fraction field, the residue
has a p-basis given by residues of elements already in that subring. -/
theorem exists_residue_pBasis_in_subring {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (h : pRank p (ResidueRing E) = n) :
    ∃ μ : Fin n → E, (∀ i, ↑(μ i) ∈ R) ∧ IsPBasis p (fun i ↦ residue (μ i)) := by
  let s : Set (ResidueRing E) := {a | ∃ x : E, ↑x ∈ R ∧ residue x = a}
  have hs : pField p s = ⊤ :=
    residue_generates hd hr _ (fun x hx _ ↦ subset_pField (s := s) ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hy'⟩ := exists_isPBasis_mem h hs
  choose x hx hx' using hy'
  rw [← funext hx'] at hy
  exact ⟨x, hx, hy⟩

/-- For a topologically generating set over a field with all radii, integral
elements in the generated subring suffice to lift a residue p-basis. -/
theorem exists_residue_pBasis_in_closure {s : Set Z}
    (hd : (Subfield.closure (k ∪ s)).topologicalClosure = E) (hr : AllRadii k)
    (h : pRank p E ≠ ⊤) :
    ∃ (m : ℕ) (μ : Fin m → UnitBall E),
      (∀ i, ((μ i : E) : Z) ∈ Subring.closure (k ∪ s)) ∧
      IsPBasis p (fun i ↦ ResidueRing.mk (μ i)) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top h (pRank_residue_le p E))
  let R := Subring.closure (k ∪ s)
  have eq : Subfield.closure (k ∪ s) = Subfield.closure (R : Set Z) :=
    le_antisymm (Subfield.closure_mono Subring.subset_closure)
      (Subfield.closure_le.mpr (Subfield.subring_closure_le _))
  rw [eq] at hd
  have hr' : AllRadii R := by
    refine ⟨fun r h ↦ ?_⟩
    obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := k) r h
    exact ⟨⟨x, Subring.subset_closure (Or.inl x.property)⟩, hx⟩
  obtain ⟨x, hx, hb⟩ := exists_residue_pBasis_in_subring hd hr' hn.symm
  let μ (i) : UnitBall E := ⟨x i, (norm_eq_one_of_independent_residues hb.independent i).le⟩
  refine ⟨n, μ, hx, ?_⟩
  simp only [← residue_coe]
  exact hb

/-- If finite p-rank is preserved under reduction, an orthonormal p-basis
can be chosen in any subring with all radii and dense fractions. -/
theorem exists_isOrthonormalPBasis_dense {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (hp : ∃ a : Fin n → E, IsPBasis p a)
    (hf : ∃ a : Fin n → ResidueRing E, IsPIndependent p a) :
    ∃ a : Fin n → E, IsOrthonormalPBasis p a ∧ ∀ i, ↑(a i) ∈ R := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hf
  have heq : pRank p (ResidueRing E) = n := by
    rw [← Nat.card_fin n]
    exact le_antisymm ((pRank_residue_le p E).trans_eq hx.pRank_eq) hy.card_le_pRank
  obtain ⟨a, ha, hb⟩ := exists_residue_pBasis_in_subring hd hr heq
  exact ⟨a, isOrthonormalPBasis_of_residue hb.independent hx.pRank_eq.le, ha⟩

end OAI.RingTheory.Frobenius
