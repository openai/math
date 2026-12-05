module
public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.TorusCap.ResonanceSlot
public import OAI.Yamabe.Monopole.TorusCharacters
public import OAI.Yamabe.Monopole.SpinorGauge
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.TorusCap.ResonanceSupport
import OAI.Yamabe.TorusCap.ResonanceBasis
import OAI.Yamabe.Gauge.ActionRestriction
import OAI.Yamabe.Monopole.CharacterIdentities

namespace OAI

/-!
# The residual cubic and string action at the wall

Consequences of the resonance calculation: the cubic factors,
and at the extreme slots the matter row is equivariant for the connected
centralizer.
-/

noncomputable section
namespace Yamabe.TorusCap.ResonanceWall
open Yamabe.Monopole Yamabe.Gauge Yamabe.Manifolds
open Chambers ResonanceSupport

variable (u : Wall) (k : Fin (u.n + 1))

local notation "low" => LowModes.lowerAxis u.t u.axis

/-! ## Weight constraints on the cubic expansion -/

-- For a nonzero coordinate of a soft field z: the weight is axial or zero.
private theorem axialZ (z : ComplexAdjoint) (hz : z ∈ LowModes.transverseSpace u.t)
    (a : Axis) (h : ComplexAdjoint.root a z ≠ 0) (q : Fin 4) (hq : q ≠ u.axis.castSucc) :
    a.coeff q = 0 := by
  have ha : a ∈ LowModes.axes u.t := by
    by_contra hn
    exact h ((LowModes.mem_transverseSpace.mp hz) a hn)
  rw [LowModes.mem_axes] at ha
  rcases a with ⟨⟨r,l⟩⟩ | _
  · rw [Axis.char_diag_inl_eq_one, u.roots_eq, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · simp [Axis.coeff]
    · simp [Axis.coeff, hq]
  · simp [Axis.coeff]

private theorem matter_support (w : Spinor) (hw : w ∈ LowModes.spinorSpace u.t) (h : u.slot k w = 0)
    (b : Weight) (hb : w b ≠ 0) :
    (∃ i : Fin u.n, b = u.weight i ∧ i.val < k.val) ∨
    (∃ j : Fin u.n, b = (u.weight j).flip ∧ k.val ≤ j.val) := by
  have hr : b ∈ u.t.res := by
    by_contra hn
    exact hb ((LowModes.mem_spinorSpace.mp hw) b hn)
  obtain ⟨i, hi⟩ := u.mem_res.mp hr
  have he := congrFun h i
  rw [u.slot_apply, Pi.zero_apply, Wall.discard] at he
  split at he
  · rcases hi with rfl|rfl
    · exact .inl ⟨i, rfl, by assumption⟩
    · exact (hb he).elim
  · rcases hi with rfl|rfl
    · exact (hb he).elim
    · exact .inr ⟨i, rfl, by omega⟩

-- Only the discarded root gives signed axial weight at most -2.
private theorem axis_lb (a : Axis) :
    let t := (if upper u.t u.axis then (1 : ℤ) else -1) * a.coeff u.axis.castSucc;
    -2 < t ∨ (t = -2 ∧ a = low) := by
  dsimp only
  rcases a with ⟨⟨r,l⟩⟩ | _
  · by_cases h : u.axis.castSucc = r.castSucc
    · have er : r = u.axis := by exact Fin.castSucc_injective _ h.symm
      subst r
      fin_cases l <;> cases he : upper u.t u.axis <;>
        norm_num [Axis.coeff, LowModes.lowerAxis, he]
    · left
      norm_num [Axis.coeff, h]
  · left
    norm_num [Axis.coeff]

-- Opposite halves i < k ≤ j. Their axial weight is 2(j-i),
-- so weight balance forces j=i+1=k and the discarded root.
private theorem adjacent (a : Axis) (i j : Fin u.n) (hi : i.val < k.val) (hj : k.val ≤ j.val)
    (h : a.coeff u.axis.castSucc + (u.weight i).coeff u.axis.castSucc +
      (u.weight j).flip.coeff u.axis.castSucc = 0) :
    a = low ∧ i.val + 1 = k.val ∧ j.val = k.val := by
  rw [Weight.coeff_flip, Pi.neg_apply, u.axial, u.axial] at h
  have hl := axis_lb u a
  dsimp only at hl
  cases he : upper u.t u.axis <;> simp [he] at h hl <;>
    rcases hl with hl|⟨hl, ha⟩
  · exfalso; omega
  · exact ⟨ha, by omega, by omega⟩
  · exfalso; omega
  · exact ⟨ha, by omega, by omega⟩

private def Hit (a : Axis) (b c : Weight) (i j : Fin u.n) : Prop :=
  a = low ∧
    ((b = u.weight i ∧ c = (u.weight j).flip) ∨ (c = u.weight i ∧ b = (u.weight j).flip))

private theorem forced
    (z : ComplexAdjoint) (w : Spinor) (hz : z ∈ LowModes.transverseSpace u.t) (hw : w ∈ LowModes.spinorSpace u.t)
    (h : u.slot k w = 0) (a : Axis) (b c : Weight)
    (hne : coeff a b c * ComplexAdjoint.root a z * w b * w c ≠ 0) :
    ∃ i j : Fin u.n, i.val + 1 = k.val ∧ j.val = k.val ∧ Hit u a b c i j := by
  simp only [ne_eq, mul_eq_zero, not_or] at hne
  rcases hne with ⟨⟨⟨hcoeff, ha⟩, hb⟩, hc⟩
  obtain ⟨q, hq, hmove⟩ := u.moving
  have transv := balanced a b c hcoeff q
  rw [axialZ u z hz a ha q hq, zero_add] at transv
  have axial := balanced a b c hcoeff u.axis.castSucc
  rcases matter_support u k w hw h b hb with ⟨i,rfl,hi⟩|⟨i,rfl,hi⟩ <;>
    rcases matter_support u k w hw h c hc with ⟨j,rfl,hj⟩|⟨j,rfl,hj⟩
  · rw [u.constant q hq i j] at transv
    exact (hmove j (by omega)).elim
  · obtain ⟨e, hi', hj'⟩ := adjacent u k a i j hi hj axial
    exact ⟨i, j, hi', hj', e, .inl ⟨rfl,rfl⟩⟩
  · rw [add_right_comm] at axial
    obtain ⟨e, hj', hi'⟩ := adjacent u k a j i hj hi axial
    exact ⟨j, i, hj', hi', e, .inr ⟨rfl,rfl⟩⟩
  · simp only [Weight.coeff_flip, Pi.neg_apply, u.constant q hq i j] at transv
    exact (hmove j (by omega)).elim

public theorem cubic_end (hp : k = 0 ∨ k = Fin.last u.n)
    (z : ComplexAdjoint) (w : Spinor) (hz : z ∈ LowModes.transverseSpace u.t) (hw : w ∈ LowModes.spinorSpace u.t)
    (h : u.slot k w = 0) : lowModeCubic z w = 0 := by
  suffices lowModeTrilinear z w w = 0 by
    change (lowModeTrilinear z w w).re = 0
    rw [this, Complex.zero_re]
  rw [tri_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  by_contra hne
  obtain ⟨i,j,hi,hj,_⟩ := forced u k z w hz hw h a b c hne
  rcases hp with rfl|rfl
  · exact Nat.succ_ne_zero _ hi
  · exact j.isLt.ne hj

private theorem one_term (i j : Fin u.n) (hi : i.val + 1 = k.val) (hj : j.val = k.val) :
    ∃ κ : ℂ, ∀ (z : ComplexAdjoint) (w : Spinor), z ∈ LowModes.transverseSpace u.t → w ∈ LowModes.spinorSpace u.t →
      u.slot k w = 0 →
      lowModeTrilinear z w w = κ * ComplexAdjoint.root low z * w (u.weight i) * w (u.weight j).flip := by
  classical
  use ∑ a, ∑ b, ∑ c, if Hit u a b c i j then coeff a b c else 0
  intro z w hz hw h
  rw [tri_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split
  · next he =>
      rcases he with ⟨rfl, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · rfl
      · exact mul_right_comm _ _ _
  · next he =>
      simp only [zero_mul]
      by_contra hne
      obtain ⟨s,t,hs,ht,hst⟩ := forced u k z w hz hw h a b c hne
      have ei : s = i := by omega
      have ej : t = j := by omega
      subst s t
      exact he hst

public theorem cubic_mid (i j : Fin u.n) (hi : i.val + 1 = k.val) (hj : j.val = k.val) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (z : ComplexAdjoint) (w : Spinor), z ∈ LowModes.transverseSpace u.t → w ∈ LowModes.spinorSpace u.t →
      u.slot k w = 0 →
      ∃ r : ℝ, 0 ≤ r ∧ lowModeCubic z w =
        r * (κ * ComplexAdjoint.root low z * w (u.weight i) * w (u.weight j).flip).re := by
  obtain ⟨κ, hk⟩ := one_term u k i j hi hj
  by_cases hκ : κ = 0
  · subst κ
    refine ⟨1, one_ne_zero, fun z w hz hw h => ⟨0, le_rfl, ?_⟩⟩
    change (lowModeTrilinear z w w).re = _
    rw [hk z w hz hw h]
    simp only [zero_mul, Complex.zero_re]
  · refine ⟨κ, hκ, fun z w hz hw h => ⟨1, zero_le_one, ?_⟩⟩
    change (lowModeTrilinear z w w).re = _
    rw [hk z w hz hw h, one_mul]

/-! ## Character of the monomial -/

private theorem balanced_low (i j : Fin u.n) (h : i.val + 1 = j.val) (q : Fin 4) :
    (low).coeff q + (u.weight i).coeff q + (u.weight j).flip.coeff q = 0 := by
  rw [Weight.coeff_flip, Pi.neg_apply]
  by_cases e : q = u.axis.castSucc
  · subst q
    rw [u.axial, u.axial]
    cases he : upper u.t u.axis <;>
      simp [Axis.coeff, LowModes.lowerAxis, he] <;> omega
  · rw [u.constant q e i j]
    simp [Axis.coeff, LowModes.lowerAxis, e]

public theorem char_mid (i j : Fin u.n) (h : i.val + 1 = j.val) (g : CentralizerGroup ∅) :
    (low).tchar g * (u.weight i).tchar g * (u.weight j).flip.tchar g = 1 := by
  obtain ⟨d, rfl⟩ := CentralizerGroup.diag_surjective g
  simp only [Axis.tchar_diag, Weight.tchar_diag, Axis.char_apply, Weight.char_apply,
    ← Finset.prod_mul_distrib, ← zpow_add, balanced_low u i j h, zpow_zero, Finset.prod_const_one]

/-! ## String representation at an extreme slot

The connected centralizer commutes with the axial holonomy, and also
with a transverse circle distinguishing the two halves of the string.
Hence its action commutes with the projection to either half. -/

-- Vanishing constraint on matrix entries.
private theorem matrix_char (g : GaugeGroup) (a b : Weight)
    (hne : Spinor.gauge g (Spinor.basis a) b ≠ 0)
    (t : TorusAngles) (hg : g ∈ Centralizer t.roots) :
    a.char t.diag = b.char t.diag := by
  have hc : Commute (DiagonalTorus.gauge t.diag) g := TorusAngles.comm_cen t hg
  have e := DFunLike.congr_fun (hc.map Spinor.gauge).eq (Spinor.basis a)
  change Spinor.gauge (DiagonalTorus.gauge t.diag) (Spinor.gauge g (Spinor.basis a)) =
    Spinor.gauge g (Spinor.gauge (DiagonalTorus.gauge t.diag) (Spinor.basis a)) at e
  rw [basis_gauge, Spinor.gauge_smul] at e
  have eb := congrArg (fun w : Spinor => w b) e
  simp only [Spinor.gauge_gauge, Spinor.smul_apply] at eb
  exact Circle.ext (mul_right_cancel₀ hne eb.symm)

-- Nonzero entries connect resonant with resonant, preserving transverse charge.
private theorem matrix_constraint (g : CentralizerGroup u.t.roots) (a b : Weight)
    (hne : Spinor.gauge g.val (Spinor.basis a) b ≠ 0) :
    (a ∈ u.t.res ↔ b ∈ u.t.res) ∧
    ∀ q : Fin 4, q ≠ u.axis.castSucc → a.coeff q = b.coeff q := by
  constructor
  · rw [TorusAngles.mem_res_iff, TorusAngles.mem_res_iff, matrix_char _ a b hne u.t g.val_mem]
  intro q hq
  let δ : TorusAngles := Pi.single q 1
  have he : a.eval δ = b.eval δ := by
    apply sub_eq_zero.mp
    apply vanishing_of_phase
    intro r
    rw [mul_sub, AddChar.map_sub_eq_div, div_eq_one]
    have hs : u.t.roots ⊆ (r • δ).roots := by
      rw [u.roots_eq, Finset.singleton_subset_iff, TorusAngles.mem_roots]
      exact ⟨0, by simp [δ, hq.symm]⟩
    have hm := matrix_char _ a b hne (r • δ) (Centralizer.mono hs g.val_mem)
    simpa only [Weight.char_diag, map_smul, smul_eq_mul] using hm
  simp only [Weight.eval_apply, δ, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
  exact_mod_cast he

private theorem same_charge (hp : k = 0 ∨ k = Fin.last u.n) (i : Fin u.n)
    (b : Weight) (hb : b ∈ u.t.res)
    (h : ∀ q : Fin 4, q ≠ u.axis.castSucc → (u.discard k i).coeff q = b.coeff q) :
    ∃ j, b = u.discard k j := by
  obtain ⟨q,hq,hmove⟩ := u.moving
  have he := h q hq
  obtain ⟨j,hj⟩ := u.mem_res.mp hb
  refine ⟨j, ?_⟩
  rcases hp with rfl|rfl
  · simp only [Wall.discard, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte] at he ⊢
    rcases hj with rfl|rfl
    · rfl
    · rw [u.constant q hq i j, Weight.coeff_flip, Pi.neg_apply] at he
      exact (hmove j (by omega)).elim
  · simp only [Wall.discard, Fin.val_last, Fin.isLt, ↓reduceIte] at he ⊢
    rcases hj with rfl|rfl
    · rw [Weight.coeff_flip, Pi.neg_apply, u.constant q hq i j] at he
      exact (hmove j (by omega)).elim
    · rfl

private theorem matrix_preserves (hp : k = 0 ∨ k = Fin.last u.n)
    (g : CentralizerGroup u.t.roots) (a b : Weight) (hne : Spinor.gauge g.val (Spinor.basis a) b ≠ 0) :
    (∃ i, a = u.discard k i) ↔ (∃ i, b = u.discard k i) := by
  have hmem (i : Fin u.n) : u.discard k i ∈ u.t.res :=
    u.mem_res.mpr ⟨i, u.discard_eq k i⟩
  obtain ⟨hr,h⟩ := matrix_constraint u g a b hne
  constructor
  · rintro ⟨i, rfl⟩
    exact same_charge u k hp i b (hr.mp (hmem i)) h
  · rintro ⟨i, rfl⟩
    exact same_charge u k hp i a (hr.mpr (hmem i)) (fun q hq => (h q hq).symm)

-- Splitting by inclusion of discarded coordinates.
private def liftSlot : (Fin u.n → ℂ) →L[ℝ] Spinor :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin u.n → ℂ) →L[ℝ] ℂ).smulRight
    (Spinor.basis (u.discard k i))

private theorem slot_lift (x : Fin u.n → ℂ) :
    u.slot k (liftSlot u k x) = x := by
  funext i
  simp only [u.slot_apply, liftSlot, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Spinor.sum_apply, Spinor.smul_apply, Spinor.basis_apply,
    (u.discard_injective k).eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem lift_slot (w : Spinor) (a : Weight) :
    liftSlot u k (u.slot k w) a = if (∃ i, a = u.discard k i) then w a else 0 := by
  split
  · next h =>
      obtain ⟨i,rfl⟩ := h
      rw [← u.slot_apply, slot_lift, u.slot_apply]
  · next h =>
      simp only [liftSlot, sum_apply, ContinuousLinearMap.smulRight_apply, Spinor.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ne : u.discard k i ≠ a := fun e => h ⟨i,e.symm⟩
      rw [Spinor.smul_apply, Spinor.basis_apply, ite_eq_right ne, mul_zero]

private theorem gauge_apply (g : GaugeGroup) (w : Spinor) (b : Weight) :
    Spinor.gauge g w b = ∑ a, w a * Spinor.gauge g (Spinor.basis a) b := by
  conv_lhs => rw [← expandW w, map_sum, Spinor.sum_apply]
  simp only [Spinor.gauge_smul, Spinor.smul_apply]

private theorem projector_commutes (hp : k = 0 ∨ k = Fin.last u.n)
    (g : CentralizerGroup u.t.roots) (w : Spinor) :
    liftSlot u k (u.slot k (Spinor.gauge g.val w)) =
      Spinor.gauge g.val (liftSlot u k (u.slot k w)) := by
  apply Spinor.ext
  intro b
  rw [lift_slot, gauge_apply _ w, gauge_apply _ (liftSlot _ _ _)]
  split
  · next hb =>
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases he : Spinor.gauge g.val (Spinor.basis a) b = 0
      · simp only [he, mul_zero]
      rw [lift_slot, ite_eq_left ((matrix_preserves u k hp g a b he).mpr hb)]
  · next hb =>
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases he : Spinor.gauge g.val (Spinor.basis a) b = 0
      · simp only [he, mul_zero]
      rw [lift_slot, ite_eq_right ((matrix_preserves u k hp g a b he).not.mpr hb), zero_mul]

public theorem exists_slotRep (hp : k = 0 ∨ k = Fin.last u.n) :
    ∃ R : SmoothRepresentation (CentralizerGroup u.t.roots) (Fin u.n → ℂ),
      (∀ g w, R.lin g (u.slot k w) = u.slot k (Spinor.gauge g.val w)) ∧
      ∀ (g : CentralizerGroup ∅) x i,
        R.lin (CentralizerGroup.incl (Finset.empty_subset _) g) x i =
          ↑((u.discard k i).tchar g) * x i := by
  let ρ : SmoothRepresentation (CentralizerGroup u.t.roots) Spinor := ⟨Spinor.gauge.comp (CentralizerGroup.sub _)⟩
  have hr (g : CentralizerGroup u.t.roots) (x : Fin u.n → ℂ) :
      liftSlot u k (u.slot k (ρ.lin g (liftSlot u k x))) = ρ.lin g (liftSlot u k x) := by
    change liftSlot _ _ (u.slot k (Spinor.gauge g.val _)) = Spinor.gauge g.val _
    rw [projector_commutes u k hp, slot_lift]
  refine ⟨ρ.retract (u.slot k) (liftSlot u k) (slot_lift u k) hr, ?_, ?_⟩
  · intro g w
    rw [SmoothRepresentation.retract_lin_apply]
    change u.slot k (Spinor.gauge g.val _) = _
    rw [← projector_commutes u k hp, slot_lift]
  · intro g x i
    rw [SmoothRepresentation.retract_lin_apply, u.slot_apply]
    obtain ⟨d, rfl⟩ := CentralizerGroup.diag_surjective g
    change Spinor.gauge (DiagonalTorus.gauge d) _ _ = _
    rw [Spinor.gauge_gauge, Weight.tchar_diag, ← u.slot_apply, slot_lift]

end Yamabe.TorusCap.ResonanceWall

end

end OAI
