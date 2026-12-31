module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-! The shift graded map gives tight kernel and range on sectors. -/

open MeasureTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open CategoryTheory.Langlands
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
    {j : Arc S T Ω} {w v : NNReal} {d a b : Ω → ℝ}

private theorem map_den_unit :
    S.map (tLUnit _).hom (j.den w d (tUnit C)) = j.kernel w d := by
  rw [den, TensorPP.lcyl, ← S.toPP.map_seq, tBraid_tLUnit, S.ten.cyl_unit]

public theorem Shift.kernel [MeasurableSpace Ω] {μ : Measure Ω} {ρ : Mor (T w) (T v)}
    (h : j.Shift ρ d a b) (hw : j.Packet μ w d) (hv : j.Packet μ v b) :
    S.pre ρ (j.kernel v b) = j.kernel w d ∧
      j.kernel v b ⊔ S.map ρ ⊤ = j.kernel v a := by
  constructor
  · rw [← map_den_unit, ← map_den_unit (d := d), S.toPP.map_hom, S.toPP.map_hom,
      ← S.toPP.pre_seq, tLUnit_inv_nat, S.toPP.pre_seq, ← hv.wCut_bot,
      h.pre, hw.wCut_bot]
  · have e := congrArg (S.map (tLUnit _).hom) (h.map (⊤ : S.pred (tUnit C)))
    rwa [hw.wCut_top, hv.gCut_top, S.toPP.map_sup, ← S.toPP.map_seq, tLUnit_nat,
      S.toPP.map_seq, S.toPP.map_hom_top, map_den_unit, map_den_unit, sup_comm] at e

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

-- Membership means full cell.
@[expose] def region (p : Nat.Primes) (χ : L.CompactPt) (C : Profile.Cell L.K) :
    Set L.CompactPt := {y | (C.layer 1).fiber χ y = logPrime p}

variable {χ : L.CompactPt} {C : Profile.Cell L.K} {a b : ℝ}

variable [SecondCountableTopology T.K]

theorem measurable_region : MeasurableSet (region p χ C) :=
  measurableSet_eq_fun ((C.layer 1).fiber_measurable χ) measurable_const

set_option backward.isDefEq.respectTransparency.types false in
lemma layer_fiber (hC : L.Whole χ p C) (ha : 0 ≤ a) :
    (C.layer a).fiber χ =ᵐ[L.compactLaw (some p)] Arc.spot (region p χ C) (logPrime p * a) := by
  filter_upwards [hC] with y hy
  have e : (C.layer a).fiber χ y = (C.layer 1).fiber χ y * a := by
    by_cases h : y ∈ MulAction.orbit (TimeGroup L.K) χ
    · obtain ⟨z,rfl⟩ := h
      rw [Profile.fiber_smul, Profile.fiber_smul, ← integral_mul_const]
      congr 1; funext d
      rw [Profile.Cell.coe_layer, Profile.Cell.coe_layer]
      simp [Set.indicator, ha]
    · rw [Profile.fiber_off _ _ _ h, Profile.fiber_off _ _ _ h, zero_mul]
  rw [e]
  simp only [Arc.spot, region, Set.indicator, Set.mem_ofPred_eq]
  split
  · congr 1
  · rw [hy.resolve_right ‹_›, zero_mul]

variable [HaveCompactArc] [B.Valid] [T.Valid]

lemma layer_mass (hχ : χ.label = some p) (hC : L.Whole χ p C) (ha : 0 ≤ a) :
    (L.compactLaw (some p)).real (region p χ C) * (logPrime p * a) = (C.layer a).mass := by
  rw [← Arc.integral_spot _ measurable_region, ← integral_congr_ae (layer_fiber hC ha),
    ← hχ, χ.integral_fiber]

lemma layer_kernel (hχ : χ.label = some p) (hC : L.Whole χ p C)
    (ha : 0 ≤ a) (hw : (C.layer a).mass ≤ w) :
    let j := hl.arc (some p)
    let d := Arc.spot (region p χ C) (logPrime p * a)
    χ.residue (hl.kernel w (C.layer a)) = j.kernel w d ∧
      j.Packet (L.compactLaw (some p)) w d := by
  have A := hl.arcLaws (some p)
  have hm := layer_mass hχ hC ha
  have H := A.shows (Arc.spot_endDate measurable_region (measure_lt_top _ _)
    (mul_nonneg (logPrime_pos p).le ha) (hm.le.trans hw))
  refine ⟨(A.kernel hw hχ).trans ?_, H.toPacket⟩
  have H' := χ.endDate hw
  rw [hχ] at H'
  exact (A.shows H').toReady.kernel_congr_ae H.toReady (layer_fiber hC ha)

lemma residue_shift (hp : p ∈ t.uses) (hχ : χ.label = some p)
    (hC : L.Whole χ p C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : (C.layer a).mass ≤ w) (hu : (u:ℝ) - w = logPrime p * b)
    (hfit : (C.layer (a+b)).mass ≤ u) :
    L.unary.pre (hl.rad p w u) (χ.residue (hl.kernel u (C.layer (a+b)))) =
      χ.residue (hl.kernel w (C.layer a)) ∧
    χ.residue (hl.kernel u (C.layer (a+b))) ⊔ L.unary.map (hl.rad p w u) ⊤ =
      χ.residue (hl.kernel u (C.layer b)) := by
  have hbu : (C.layer b).mass ≤ u := (Profile.mass_le_mass
    (Profile.Cell.layer_mono le_rfl (le_add_of_nonneg_left ha))).trans hfit
  obtain ⟨e,h⟩ := hl.layer_kernel hχ hC ha hw
  obtain ⟨e',h'⟩ := hl.layer_kernel hχ hC (add_nonneg ha hb) hfit
  rw [e, e', (hl.layer_kernel hχ hC hb hbu).1]
  have hp₀ := (logPrime_pos p).le
  have z := (hl.arcLaws (some p)).shift hp rfl measurable_region
    (mul_nonneg hp₀ hb) (mul_nonneg hp₀ ha) ((layer_mass hχ hC ha).le.trans hw) hu
  rw [add_comm (_ * b), ← mul_add] at z
  exact z.kernel h h'

lemma origin [WindowCore] [HaveCanSpec]
    (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    (hχ : χ.label = some p) (hC : L.Whole χ p C) :
    hl.Origin q χ p C := by
  have h := hl.skid_residue hq χ (by simpa [hχ])
  have H {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      L.unary.ran (χ.residue (hl.endom q p (C.layer (a+b)) (logPrime p*b))) =
        L.unary.ker (χ.residue (hl.rest q (C.layer (a+b)) (C.layer b))) ∧
      L.unary.ker (χ.residue (hl.endom q p (C.layer (a+b)) (logPrime p*b))) =
        L.unary.ker (χ.residue (hl.rest q (C.layer (a+b)) (C.layer a))) := by
    let w := (C.layer (a+b)).tightWidth
    have hw : (C.layer a).mass ≤ w :=
      Profile.mass_le_mass (Profile.Cell.layer_mono le_rfl (le_add_of_nonneg_right hb))
    have hw' : (C.layer b).mass ≤ w :=
      Profile.mass_le_mass (Profile.Cell.layer_mono le_rfl (le_add_of_nonneg_left ha))
    let u := w + (logPrime p * b).toNNReal
    have le : w ≤ u := le_self_add
    have hu : (u:ℝ) - w = logPrime p * b := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (logPrime_pos p).le hb),
        add_sub_cancel_left]
    obtain ⟨e,e'⟩ := hl.residue_shift hp hχ hC ha hb hw hu le
    have rχ {X} (x : L.unary.pred X) :
        χ.residue x = (L.compactCalendar.tangent χ).obs.sp x := rfl
    simp only [rest, rχ] at e e' ⊢
    rw [h.endom_sp, ran_link, ker_link, e, e', h.pre_kernel hw' le, h.proj_sp hw',
      h.proj_sp hw, ker_link, ker_link]
    exact ⟨(L.unary.toPP.pre_aid _).symm, (L.unary.toPP.pre_aid _).symm⟩
  exact ⟨fun ha hb => (H ha hb).1, fun ha hb => (H ha hb).2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
