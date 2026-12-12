module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.SingleTest
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Residue
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.Cost.UpperRecovery
import OAI.NumberTheory.ABC.Cost.FocusResult
import all OAI.NumberTheory.ABC.Cost.FinalAssembly
import OAI.NumberTheory.ABC.Cost.FinalNumbers
import OAI.NumberTheory.ABC.Cost.Copy
import OAI.NumberTheory.ABC.ScaleBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# Assembly of the price argument

Given a price with menu and recovery, choose the pivotal label
entirely upstairs by `markedTensorBound`. Then choose a single residue
good both for decoding and for recovering on one fixed tensor (the
matching tensor for that label). Test there, and observe that the
activation inequality is a numerical contradiction.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding aspect NoTransport
open Real (log)

/-- Crude growth estimate needed to choose the pivotal label. -/
private lemma price_growth {σ : Scale} {P y x : ℝ}
    (hy : y ≤ P) (hx : P - 3 * σ.n * σ.S ^ 120 ≤ x) :
    y - x ≤ 100 * σ.n * σ.B := by
  have := σ.S_gt_one.le
  calc
    _ ≤ 3 * σ.n * σ.S ^ 120 := by linear_combination hy + hx
    _ ≤ _ := by unfold Scale.B; gcongr <;> norm_num

/-- Incompatibility of transport and saving (variant of Main `lem:price`). -/
public theorem noTransport : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  have recover : Recovery H := recovery_of_productFormulaAt H pf

  -- Pick the pivotal label upstairs.
  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i

  -- Choose a good residue and test there.
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i

  -- Apply activation. Its inequality contradicts the numbers.
  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using aspect d r
  refine (Final.mismatch σ hU.upper size).not_ge ?_
  refine activation σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
