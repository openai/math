module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Filtration
public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows
import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction
import OAI.NumberTheory.Transcendence.Schanuel.Register.Radius

/-!
# Existence of measurements on finite intervals

At a generic specialization exponent, truncating a split filtration to a sufficiently wide
interval of weights preserves relative lengths. Truncation of the frame images also preserves
disc interpolation and the image and preimage laws for integral maps. This proves
`MeasurementExistence` from the digit and weight estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

section

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ## Weight cuts and measurements -/

namespace SplitFiltration

open WeightCut

variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ} (s : SplitFiltration M S N)

/-- FrameImage and cut. -/
def light (R : ℕ) (X : Profile M.U I) : Register M.toScaledFamily (outer M R) I :=
  wcut M R X.wt (s.total (dial M.K) X).val

variable {R : ℕ} {X : Profile M.U I} {Y : Profile M.U J}
variable {η : ℝ} {d : WeightScale M.K}

lemma band_light [DigitScale.Facts] : (s.light R X).Band 0 1 :=
  (s.total ..).band.forward (M.quasi_slice ..)

omit [MatrixLaws M] [DecidableEq I] in
lemma discContraction_wcut [DigitScale.Facts] (w : I → ℕ) : DiscContraction (wcut M R w) :=
  LimitState.discContraction_forward (M.quasi_slice ..)

namespace RegularSplit

variable {s}

lemma marker (h : s.RegularSplit η) : (s.B I).val = FullRegister.marker M I :=
  marker_lineup _ h.zero

lemma mem (h : s.RegularSplit η) (hx : X.ScaledTame d S N) :
    (s.total d X).val ∈ Set.Icc (s.A I).val (FullRegister.marker M I) :=
  ⟨s.low_total hx, by rw [← h.marker]; exact s.high_total hx⟩

lemma disc_light [DigitScale.Facts] (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    {X : DiscPoints ι → Profile M.U I} (hx : Interpolable (dial M.K) S N X) :
    Disc (fun z => s.light R (X z)) := by
  have hw (i) := ((hx.tame (still ι)).wt_le i).trans hr
  have g := s.total_disc h.ripple hx
  refine ((discContraction_wcut _).disc (he _ _ hw) g (fun z => h.mem (hx.tame z))).congr (fun z => ?_)
  rw [light, hx.wt z (still ι)]

variable [WeightCut.Contract]

lemma exact_eventually (h : s.RegularSplit η) : ∀ᶠ R in atTop, Exact M R s.foot.val :=
  WeightCut.exact_eventually s.foot.band
    (by rw [← h.zero]; exact (show s.foot ≤ s.p 0 from
      inf_le_left.trans (s.anti (Nat.zero_le N))))
    (h.zero ▸ h.resolved)

lemma lamp_light (R : ℕ) (h : s.RegularSplit η) :
    s.light R (paired (fun _ : I => 0) 1) =
      Register.step _ _ _ (WeightCut.mid M R) := by
  rw [light, lamp, h.marker]
  exact wcut_marker M R I

variable [DigitScale.Facts]

lemma length_light (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) :
    (s.light R X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum s.cost)) := by
  have hw i := (hx.wt_le i).trans hr
  have hm := h.mem hx
  apply s.size_after _ R hx
  rw [← length_val, h.marker, map_mul, map_ofNat, map_sum]
  simp_rw [map_add, map_natCast]
  rw [← length_wcut_marker M R hw]
  exact (discContraction_wcut _).length_sub (he _ _ hw) ⟨hm.1.trans hm.2,le_rfl⟩ hm

variable {z : ι → Matrix J I ℤ}

omit [StateSpace.Facts] [DigitScale.Facts] [WeightCut.Contract] [MatrixLaws M]
    [DecidableEq I] [DecidableEq J] in
lemma near_iAct (n : ι → ℕ) (z : ι → Matrix J I ℤ) :
    M.Near (Register.q n ((matrixGerm M.U z).map (glow M.U))) (fun i => ComplexDigits.iAct _ (z i)ᵀ) :=
  .of_eventually ((Register.q_glow ..).mono fun _ e => congrFun e)

omit [DigitScale.Facts] in
lemma arrow_light (h : s.RegularSplit η) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.ScaledArrow (dial M.K) S Y (matrixGerm M.U z)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (z i)ᵀ) (s.light R Y) (s.light R X) := by
  have harr := wire_le.mp (s.push_total_le hx hy ha (realEntries_dyadic _ _ _ _))
  exact (arrow_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    (s.total ..).band (s.total ..).band (h.mem hx).2 (h.mem hy).2 ha.bound harr).map.of_near
      (near_iAct ..)

lemma back_light (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.Surj M.K S Y (matrixGerm M.U z)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (z i)ᵀ) 0 (s.light R X) = s.light R Y := by
  rw [← LimitState.back_near (M.quasi_q ..) (near_iAct ..)]
  exact (push_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    ha.bound ha.wt ha.integral_split s.foot.band (maxwell_iff.mp s.foot_maxwell)
    he (h.mem hx)).trans (congrArg _ (congrArg BoundedObject.val
      (s.push_total hx hy ha (realEntries_dyadic _ _ _ _))))

lemma forward_light (s : SplitFiltration M S N) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.Inj M.K S Y (matrixGerm M.U z)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (z i)ᵀ) 1 (s.light R Y) = s.light R X := by
  rw [← LimitState.forward_near (M.quasi_q ..) (near_iAct ..)]
  exact (pull_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    ha.bound (s.total ..).band).trans (congrArg _ (congrArg BoundedObject.val
      (s.pull_total hx hy ha (realEntries_dyadic _ _ _ _))))

lemma measuring (h : s.RegularSplit η) :
    ∀ᶠ R in atTop, Nonempty (Measurement M.toScaledFamily M.K S N R η) := by
  filter_upwards [h.exact_eventually, eventually_ge_atTop N] with R he hr
  exact ⟨{
    midscale := s.mid
    a := s.cost
    a_zero := s.cost_zero
    inc := h.inc
    x := s.light R
    bandDial _ := s.band_light
    lengthDial hx := h.length_light he hr (hx.swing _)
    lamp _ := h.lamp_light R
    arrowDial hx hy _ ha := h.arrow_light hr (hx.swing _) (hy.swing _) (ha.swing _)
    backDial hx hy _ ha := h.back_light he hr (hx.swing _) (hy.swing _) ha
    forwardDial hx hy _ ha := forward_light s hr (hx.swing _) (hy.swing _) ha
    disc hx := h.disc_light he hr (hx.swing _)
  }⟩

end RegularSplit

end SplitFiltration

/-! ## Supplying the digital protocol -/

namespace BoundedObject

omit [StateSpace.Facts] in
lemma RealEntries.map_germConj {I J : Type} {u : Ultrafilter ι}
    {g : Matrix J I (UltraGerm u ℂ)} (hg : RealEntries g) :
    g.map (germConj u) = g := by
  ext j i
  obtain ⟨f,h⟩ := hg j i
  rw [Matrix.map_apply, h, germConj_mk]
  simp

variable [DigitScale.Facts]

local instance : MatrixBounds M where
  q_quasi := M.quasi_q _
  lineup_band x := Register.band_lineup.mpr ⟨zero_le_one,fun i => (x i).band⟩

lemma protocol : MatrixLaws M where
  wire_one := RankAdjunction.ext fun x => BoundedObject.ext (Register.push_one x.band.lower)
  wire_mul hg hh := RankAdjunction.ext fun x => BoundedObject.ext (Register.push_mul hg hh x.val)
  wire_lineup h := wire_le.mpr (Register.arrow_lineup_lineup.mpr fun j i => wire_le.mp (h i j))
  shaft_lineup z x := BoundedObject.ext (Register.push_lineup_scalar z _)
  lineup_mono := fun h => Register.lineup_mono h
  lineup_length x := Register.length_lineup _
  lineup_sup x y := BoundedObject.ext (Register.lineup_sup ..).symm
  lineup_inf x y := BoundedObject.ext (Register.lineup_inf ..).symm
  marker_lineup x hx := by rw [repeatAt, lineup_val]; simp_rw [hx]; exact FullRegister.lineup_marker
  bar_lineup x := BoundedObject.ext (Register.conj_lineup _)
  maxwell_bar hx := maxwell_iff.mpr (maxwell_iff.mp hx).conj
  bar_push hg x := BoundedObject.ext <| by
    rw [wire_push_val, bar_val, bar_val, wire_push_val, Register.conj_push, hg.map_germConj]
  tight_kill hx hy _ hz := by
    apply wire_le.mpr
    apply FullRegister.arrow_tiny hx hy
    rintro ⟨⟩ ⟨⟩
    simpa

end BoundedObject

end

public theorem MeasurementExistence.of_estimates [DigitScale.Facts] [WeightCut.Contract] :
    MeasurementExistence where
  measure := by
    intro _ ι M _ _ l h' N
    have : MatrixLaws M := BoundedObject.protocol
    obtain ⟨bad,hbad,h⟩ := l.exists_regularSplit h' N
    refine ⟨bad,hbad,fun β lo lt ok => ?_⟩
    obtain ⟨_,hs⟩ := h β lo lt ok
    exact hs.measuring

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
