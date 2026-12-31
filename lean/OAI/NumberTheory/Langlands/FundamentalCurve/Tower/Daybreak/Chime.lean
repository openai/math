module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Ringing
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
The sample theta-compatible germ, from the compact shifts. Consequently
far windows read both axes in the diagonal calendar.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

variable [B.Valid] [T.Valid] [HaveRestoration]
  (d : (roof T).FarChoices) (g : ReturnGerm B.P)

private theorem heard (q : LieQuotient T.K) (h : PIndex B.P)
    (hh : h.2.1 ∈ (T.motion q).retained) :
    TimeGroup.map q.proj (tauBack h.1 * (show T.Z from (d.far h).jump)) =
      (T.motion q).sample.theta h := by
  have good := (T.mem_restored q _).mp (T.motion_retained_subset q hh)
  have time := (d.far h).time
  rw [d.prime] at time
  refine Prod.ext (Multiplicative.toAdd.injective ?_) ?_
  · change -h.1 + _ = _ - h.1
    rw [time, sub_eq_add_neg, add_comm]; rfl
  change q.proj (1 * (d.far h).jump.2) = (T.motion q).h _ _
  rw [one_mul, T.motion_h_eq q hh]
  refine (good.displacement_eq (T.rational_primePt ..) ?_).symm
  have e : (FinPlace.ratEquiv.symm h.2.1).p = h.2.1 := FinPlace.ratEquiv.apply_symm_apply _
  erw [PlacePt.mem_D, FinPlace.q_rat, e, ← time]
  have fix := (d.far h).fixes
  rw [d.pt] at fix
  exact fix

variable [LevelSampleAPI]

theorem hears :
    Tendsto (fun h => tauBack h.1 * (show T.Z from (d.far h).jump))
      g.filter (𝓝 (g.theta T.sample)) := by
  have per (q : LieQuotient T.K) :
      Tendsto (fun h => TimeGroup.map q.proj (tauBack h.1 * (show T.Z from (d.far h).jump)))
        g.filter (𝓝 (TimeGroup.map q.proj (g.theta T.sample))) := by
    have eq : TimeGroup.map q.proj (g.theta T.sample) = g.theta (T.motion q).sample :=
      (Level.lie q).theta g
    rw [eq]
    apply (g.tendsto_theta _).congr'
    exact (g.tendsto_prime.eventually (Valid.retained_cofinite q)).mono fun h hh =>
      (heard T d q h hh).symm
  refine (Prod.tendsto_iff ..).mpr ⟨(per ⊥).fst_nhds, ?_⟩
  intro U hU
  obtain ⟨q, V, op, m, sub⟩ := LieQuotient.basis hU
  exact Filter.mem_of_superset ((per q).snd_nhds (op.mem_nhds m)) (fun _ h => sub h)

variable [HaveUnaryGerm] [HaveCompactRead] [T.ProductLaws]

theorem ringing : Ringing T (d.ultra g) := by
  intro z s X I t b
  let xs := fun (h : PIndex B.P) => @aperture _ _ T (z / (d.far h).jump)
  let diag := T.diagLaws (show false ≠ true by decide)
  have ht := T.unaryGermLaw (show false ≠ true by decide) g _ (hears T d g) z s
    t (both T) (@xs) b
    (by
      rintro Y (⟨_ | _, x⟩)
      · exact .inl (T.axis_const (show true ≠ false by decide) x)
      · exact .inr ⟨x, rfl⟩)
    (by
      rintro h Y (⟨_ | _, x⟩)
      · exact ((diag.tangent _).fixed (T.axis_const (show true ≠ false by decide) x)).symm
      · rw [both, diag.residue_axis, mul_inv_rev, ← mul_assoc, inv_mul_cancel_right, ← div_eq_mul_inv]; rfl)
  apply tendsto_map'_iff.mpr
  refine ht.congr fun h => ?_
  dsimp only [Function.comp_apply]
  have duration : (d.far h).duration z = deltaPrime h.2.1 * scale z := by
    rw [Ground.Far.duration, d.prime]; rfl
  rw [duration, scenePt, d.pt]
  exact congrArg (· / _) ((roof T).evalRead_same (some h.2.1) h.2.2 _ t (@xs h) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak
