module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ApproximationData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ContactJetReduction
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ModelReduction

/-!
# Coordinates over the active and dormant residues

The same bounded polynomial lifts can be reduced in two ways. In the active
residue, the coefficients agree with the prescribed jets. In the dormant residue,
the lifts reduce to zero.
-/

@[expose] public noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Encoding Filter

variable {r : FilteredTestSystem} {I : Type} {c : GrowthScale I}

structure ResidueRealization (v : DiagramScale r c) (s : ℝ) where
  mem : s ∈ c.interval
  L : Bool → I → r.shape.Lifts ℂ
  low (arc i) : r.shape.Low (L arc i)
  effect (arc) : ∀ᶠ i in c.U,
    JetErrorBound (c.k i) c.a s r.encodingShape (L arc i) ((v.torusCenters i).q arc true arc) arc (v.page i).jetPolynomials

abbrev DiagramScale.amplitude (v : DiagramScale r c) (arc : Bool) (i : I) :=
  commonMultiplierJet r.R ((v.torusCenters i).q arc true arc)

namespace ResidueRealization

variable {v : DiagramScale r c} {s : ℝ} (S : ResidueRealization v s) {ρ : LogScale c.U}

/-- Actual frame coordinates. -/
def coor (arc : Bool) : Matrix r.Wire r.Wire (UltraGerm c.U ℂ) :=
  matrixGerm c.U (fun i => (r.shape.model (v.contactJetData arc i).ℓ (S.L arc i))⁻¹.val)

/-! ## Dormant -/

lemma reduce_zero (hρ : ∀ i, ρ.height i = c.k i ^ s) (arc : Bool) :
    ModelReducesTo (subexponentialPlace ρ) (S.L arc) 0 := by
  refine ModelReducesTo.zero fun o k m => (subexponentialPlace_maps_zero _).mpr ?_
  rw [ρ.low_seqGerm]
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [S.effect arc] with i hi
  rw [hρ]
  convert hi.small o k m using 2
  ring

lemma dormant (hρ : ∀ i, ρ.height i = c.k i ^ s) (arc : Bool) :
    ∃ ℓ, MapsMat (subexponentialPlace ρ) (S.coor arc) (r.shape.model ℓ 0)⁻¹.val := by
  have hr := ResidueScale.bottom S.mem hρ
  choose ℓ hℓ using fun k =>
    MapsSeq.of_mem ((mem_subexponentialPlace _).mpr ((v.ℓ_rate arc k).toSub hr.hi hr.pos))
  exact ⟨ℓ, (S.reduce_zero hρ arc).coor (S.low arc) hℓ⟩

/-! ## Active -/

variable (hr : ResidueScale c s ρ)
include hr

private lemma dom_unit {z : I → ℂ} (hz : ∀ᶠ i in c.U, ‖z i‖ ≤ 1) :
    seqGerm c.U z ∈ (moderatePlace ρ).dom :=
  hr.dom_rate hr.pos ((c.expRate_const _ le_rfl).of_bound hz)

lemma reduce_lifts (arc : Bool) : ∃ h, ModelReducesTo (moderatePlace ρ) (S.L arc) h := by
  refine ModelReducesTo.exists_of_mem (S.low arc) (fun o k m => dom_unit hr ?_)
  filter_upwards [S.effect arc] with i hi
  refine (hi.small o k m).trans (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (div_nonneg (Real.rpow_nonneg (c.k_pos i).le _) (by norm_num))

include S in
lemma reduce_amp (arc : Bool) :
    ∃ A, MapsJetSeq (moderatePlace ρ) (v.amplitude arc) A ∧ Jet.constant A ≠ 0 := by
  obtain ⟨A, hA⟩ : ∃ A, MapsJetSeq (moderatePlace ρ) (v.amplitude arc) A :=
    MapsJetSeq.of_mem (fun d => dom_unit hr ((S.effect arc).mono fun _ hi => hi.multiplier_coeff_le d))
  exact ⟨A, hA, hr.ne_zero hA.constant (by norm_num : (0:ℝ) < 3)
    ((S.effect arc).mono fun _ hi => hi.multiplier_constant_norm_ge)⟩

omit hr in
lemma error (arc : Bool) (o : Bool) (k : r.shape.In) (d : ThetaLimit r.n →₀ ℕ)
    (hd : d.degree < r.shape.level k) :
    ∀ᶠ i in c.U,
      ‖(S.L arc i o k).coeff d -
        Jet.coeff d (((v.contactJetData arc i).τ⁻¹ ^ r.shape.level k) •
          (v.amplitude arc i * ((v.contactJetData arc i).jetRankData arc).plan o k))‖ ≤
        Real.exp (-(c.k i ^ (1 + c.a / 16))) := by
  filter_upwards [S.effect arc] with i hi
  have h := hi.error o k d hd
  rw [DiagramScale.contactJetData, InterpolationInput.plan_eq]
  by_cases hek : r.encodingShape.extra k ≤ arc
  · rw [ite_eq_left hek] at h ⊢
    exact h
  · rw [ite_eq_right hek] at h ⊢
    rw [mul_zero, smul_zero, map_zero]
    exact h

lemma active {arc : Bool} {a : ContactJetData r (ModerateResidueField ρ)}
    (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a) :
    ∃ h A,
      MapsMat (moderatePlace ρ) (S.coor arc) (r.shape.model a.ℓ h)⁻¹.val ∧
      r.shape.Low h ∧
      (a.jetRankData arc).LiftAgreement a.τ A h ∧
      Jet.constant A ≠ 0 := by
  obtain ⟨h, hh⟩ := S.reduce_lifts hr arc
  obtain ⟨A, hA, hne⟩ := S.reduce_amp hr arc
  refine ⟨h, A, hh.coor (S.low arc) ha.ℓ, hh.low (S.low arc), ?_, hne⟩
  intro o k d hd
  have ht := (ha.τ.inv (v.τ_ne ha)).pow (r.shape.level k)
  have hm := (hA.mul (ha.plan arc o k)).smul ht d
  apply (hh o k d).unique
  have hgap : 1 < 1 + c.a / 16 := by linarith only [c.a_pos]
  exact hm.of_distance (hr.maps_zero hgap (S.error arc o k d hd))

end ResidueRealization
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
