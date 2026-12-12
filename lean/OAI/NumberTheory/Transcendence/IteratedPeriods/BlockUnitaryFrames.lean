module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskFrameJetBounds
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
import OAI.Analysis.GradedUnitaryMatrices
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart

/-!
# Block-unitary symmetry of polarized flag frames

The frames presenting a polarized flag form a coset of the unitary group
preserving its grading. When the frame family admits local exponential jet
sections, its graph over a compact set is compact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Filter Topology OAI.Analysis MumfordTate.Spec MumfordTate.Spec.Pairing
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n] {p : n → ℤ}
  {d : n → ℕ} {B : Pairing n} {F : Filtration n} {g h : GL n ℂ}

lemma push_standardFiltration_of_shiftGE {X : Mat n} (u : IsUnit X) (h : ShiftGE p p 0 X) :
    push X (standardFiltration p) = standardFiltration p := by
  apply push_eq_of_maps u (fun _ => le_rfl)
  intro r x hx i hi
  apply Finset.sum_eq_zero
  intro j _
  change X i j * x j = 0
  by_cases e : p j < r
  · rw [hx j e, mul_zero]
  · rw [h (i := i) (j := j) (by omega), zero_mul]

lemma standardFiltration_projector (p : n → ℤ) (r : ℤ) :
    (standardPairing p).P (standardFiltration p) r = diagonal (fun i => if r ≤ p i then 1 else 0) := by
  have h := PolarizedFlagFrame.standardPairing_frame p
  simpa using PolarizedFlagFrame.P_columns h.positive h.grade r

private lemma standardFrame_iff_isGradedUnitary (o : HodgeDegreeReversed p d) :
    PolarizedFlagFrame (standardPairing p) (standardFiltration p) p g.val ↔ IsGradedUnitary d g := by
  have hstd := PolarizedFlagFrame.standardPairing_frame p
  obtain ⟨m, hm⟩ := o
  have eq (i j) : (d i : ℤ) - d j ≠ 0 ↔ p i ≠ p j := by rw [hm, hm]; omega
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · intro i j ne
      have c (r) := PolarizedFlagFrame.P_columns hg.positive hg.grade r
      simp_rw [standardFiltration_projector] at c
      have c' (r) := congrArg (fun X : Mat n => X i j) (c r)
      rcases ((eq i j).mp ne).lt_or_gt with l|l
      · simpa [l.not_ge] using (c' (p j)).symm
      · simpa [l.not_ge] using c' (p i)
    · have h := hstd.metric
      rw [conjTranspose_one, one_mul, mul_one] at h
      simpa [h] using! hg.metric
  · rintro ⟨s, u⟩
    have s' : ShiftHomog p p 0 g.val := by
      intro i j ne
      exact s ((eq i j).mpr (sub_ne_zero.mp ne))
    refine ⟨g.isUnit, hstd.step, push_standardFiltration_of_shiftGE g.isUnit s'.ge, ?_⟩
    have comm : standardPairingMatrix p * g.val = g.val * standardPairingMatrix p := by
      ext i j
      by_cases e : p i = p j
      · simp [standardPairingMatrix, e, mul_comm]
      · simp [standardPairingMatrix, s ((eq i j).mpr e)]
    change star g.val * standardPairingMatrix p * g.val = _
    rw [mul_assoc, comm, ← mul_assoc, u, one_mul]

lemma polarizedFlagFrame_iff_isGradedUnitary (o : HodgeDegreeReversed p d) (hg : PolarizedFlagFrame B F p g.val) :
    PolarizedFlagFrame B F p h.val ↔ IsGradedUnitary d (g⁻¹ * h) := by
  rw [← standardFrame_iff_isGradedUnitary o]
  constructor
  · intro hh
    rw [Units.val_mul, GeneralLinearGroup.coe_inv, ← hg.normalize_self]
    exact hg.normalize hh
  · intro hh
    have t := hg.compose_standard hh
    rw [hg.push, ← Units.val_mul, mul_inv_cancel_left] at t
    exact t

lemma norm_det_inv_mul_eq_one {G : Filtration n} (hg : PolarizedFlagFrame B F p g.val) (hh : PolarizedFlagFrame B G p h.val) :
    ‖(g⁻¹ * h).val.det‖ = 1 := by
  let S : Mat n := g.val⁻¹ * h.val
  have e : Sᴴ * standardPairingMatrix p * S = standardPairingMatrix p := (hg.normalize hh).diag
  have nz : ‖(standardPairingMatrix p).det‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((isUnit_iff_isUnit_det (standardPairingMatrix p)).mp (standardPairing p).isUnit).ne_zero
  have s : ‖S.det‖ * ‖S.det‖ = 1 := by
    apply mul_right_cancel₀ nz
    have q := congrArg (fun X : Mat n => ‖X.det‖) e
    simpa [mul_assoc, mul_left_comm, mul_comm] using q
  rw [Units.val_mul, GeneralLinearGroup.coe_inv]
  change ‖S.det‖ = 1
  nlinarith only [s, norm_nonneg S.det]

lemma frameLogSize_eq_of_isGradedUnitary (t : IsGradedUnitary d (g⁻¹ * h)) : frameLogSize g = frameLogSize h := by
  have r := frobenius_norm_mul_of_unitary t.2 g.val
  rw [← Units.val_mul, mul_inv_cancel_left] at r
  have l := frobenius_norm_unitary_mul t.2 (h⁻¹).val
  rw [← Units.val_mul, mul_inv_cancel_right] at l
  rw [frameLogSize, frameLogSize, r, l]

lemma isCompact_frameGraph (d : n → ℕ) {A : ℂ → Set (GL n ℂ)} {K : Set ℂ}
    (k : IsCompact K) (j : ∀ z ∈ K, ∃ g s, BoundedFrameJet d A z g s)
    (act : ∀ z ∈ K, ∀ g ∈ A z, ∀ h, h ∈ A z ↔ IsGradedUnitary d (g⁻¹ * h)) :
    IsCompact {p : ℂ × GL n ℂ | p.1 ∈ K ∧ p.2 ∈ A p.1} := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l hl
  change ∀ᶠ p in l.toFilter, p.1 ∈ K ∧ p.2 ∈ A p.1 at hl
  obtain ⟨z, hz, hzlim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp k (l.map Prod.fst)
    (hl.mono (fun _ h => h.1))
  change Tendsto Prod.fst l.toFilter (𝓝 z) at hzlim
  have s : Tendsto (fun p => p.1 - z) l.toFilter (𝓝 0) := by simpa using hzlim.sub_const z
  obtain ⟨_, _, _, _, _, f, _, hf, c, _⟩ := j z hz
  let u (p : ℂ × GL n ℂ) := (f (p.1 - z))⁻¹ * p.2
  have e : ∀ᶠ p in l.toFilter, IsGradedUnitary d (u p) := by
    filter_upwards [hl, s.eventually hf] with p hp hf'
    exact (act _ hp.1 _ (by simpa using hf') _).mp hp.2
  obtain ⟨v, hv, hvlim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_gradedUnitary d) (l.map u) e
  change Tendsto u l.toFilter (𝓝 v) at hvlim
  have b : f 0 ∈ A z := by simpa using hf.self_of_nhds
  have t : Tendsto f (𝓝 0) (𝓝 (f 0)) :=
    Units.isOpenEmbedding_val.tendsto_nhds_iff.mpr c.continuousAt
  refine ⟨(z, f 0 * v), ⟨hz, (act z hz _ b _).mpr (by simpa using hv)⟩, ?_⟩
  have ts : Tendsto Prod.snd l.toFilter (𝓝 (f 0 * v)) := by
    simpa [u, Function.comp_def] using (t.comp s).mul hvlim
  exact tendsto_id'.mp (hzlim.prodMk_nhds ts)

end OAI.NumberTheory.Transcendence.IteratedPeriods
