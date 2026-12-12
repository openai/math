module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FlatFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy

/-!
# Canonical gauge

Compute on two prototypical quotients (flat torus;
modular with cusps). Three evaluations encoded by prices suffice.
Thus on the orbit-formula domain we get the desired uniqueness,
via the limiting formula for integral monodromy.

Deck action proof taken from SweepEstimates.ThermalInput (`fee`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceEnergy SurfaceMetric Matrix Set MeasureTheory
open scoped Matrix.Norms.Frobenius Cabin MatrixGroups

theorem Cancellation.of_prerequisites : Cancellation :=
  ⟨fun α γ => by ring, fun _ _ => sq_nonneg _, by norm_num⟩

namespace Depot
variable (F : LevelThreeModel)

lemma reef_cast (d : deck F.p) :
    ∃ γ : SL(2, ℝ), (∀ z, d.val z = γ • z) ∧ (F.mon Bool d).map Int.cast = scene Bool γ := by
  obtain ⟨γ,rfl⟩ := F.gamma.surjective d
  refine ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) γ.val, fun z => F.gamma_apply γ z, ?_⟩
  rw [LevelThreeModel.mon, MulEquiv.symm_apply_apply]
  exact map_scene Bool (Int.castRingHom ℝ) _

variable [Digit] (Q : CrossCharts) (g : ConformalMetric Q.S)
  {A : Arena} {t : Therm}

def reefFee (a b : ComplexState A t Unit) : ℝ :=
  4 * StateSpace.price F.p (disk a b) / F.g.area.real univ

def crossFee (s : Bool) (a b : ComplexState A t Unit) : ℝ :=
  StateSpace.price Q.p (Tape.strip s a b) / g.area.real univ

def card : PairGauge where
  M a b α γ :=
    let x := crossFee Q g true a b
    let y := crossFee Q g false a b
    α^2 * x + γ^2 * y + α*γ*(reefFee F a b - x - y)

lemma card_H (a b : ComplexState A t Unit) : (card F Q g).H a b = reefFee F a b := by
  simp [card, PairGauge.H]

variable {g} [A.FlagInterpolation] [A.Fold] {a b : ComplexState A t Unit}

lemma reef_house (R : Rotation) [StateLaws] [Keel] (h : Arc a b) :
    StateSpace.House F.g (F.mon Bool) (disk a b) :=
  R.house_disk F.fleet F.fits h (F.mon_rep _) (reef_cast F)

variable [A.Spry] [Cabin] [Keel] {B : Form (ComplexState A t Bool)}

lemma cross_fee (s) (hg : Fits .flat Q.p g) (h : Edge a b)
    {D} (hB : Appraisal B) (M : OrbitDensityFormula general glCoord (pair a b) B D) :
    crossFee Q g s a b = probe D (Tape.ax s) (Tape.ay s) := by
  obtain ⟨D',M'⟩ := tuneGL hB h.2.2
  rw [M.eq_gl (M'.asFormula hB).bill, crossFee, Tape.price s Q hg h hB M',
    mul_div_cancel_right₀ _ (water Q.fleet hg).ne']

variable [MeshCosts.Scale.{1,1}]

lemma reef_fee (R : Rotation) (h : Arc a b)
    {D} (hB : Appraisal B) (M : OrbitDensityFormula special suCoord (pair a b) B D) :
    reefFee F a b = suProbe D := by
  obtain ⟨D',M'⟩ := tuneSU hB h.2.2
  rw [M.eq_su (M'.asFormula hB).bill, reefFee,
    show StateSpace.price F.p (disk a b) = _ from
      (hB.price F.fleet F.fits (reef_house F R h)).symm.trans (R.wages F.fleet F.fits h hB M').2]
  have := (water F.fleet F.fits).ne'
  field_simp

lemma fit (R : Rotation) (hg : Fits .flat Q.p g) : Matches (card F Q g) := by
  intro _ _ _ _ _ a b ha hb B hB
  constructor
  · intro hl D M α γ
    have h : Edge a b := ⟨ha,hb,hl⟩
    have u := edge_arc h
    obtain ⟨_,M'⟩ := formulas.su u.2.2 hB
    simp only [card,cross_fee Q _ hg h hB M, reef_fee F R u hB M'.bill,
      ← probe_gl_su M M'.bill]
    exact (probe_combo D α γ).symm
  · intro hl D M
    exact (card_H ..).trans (reef_fee F R ⟨ha,hb,hl⟩ hB M)

end Depot

theorem Meter.of_prerequisites [Cabin] [Keel] [MeshCosts.Scale.{1,1}]
    [Cross] [Triad] (R : Rotation) : Meter where
  canonical := by
    obtain ⟨F⟩ := Triad.reef
    obtain ⟨Q⟩ := Cross.torus
    obtain ⟨_,hg⟩ := Keel.gown Q.fleet.toModel
    exact Classical.epsilon_spec (p := Matches) ⟨_,Depot.fit F Q R hg⟩
  formulas := Vec.formulas
  atA h := meterAt h
  special_iff := Vec.special_iff
  su_coord := ⟨CyclicCoordinates.read_one, CyclicCoordinates.play, CyclicCoordinates.play_zero, CyclicCoordinates.play_smooth.analyticAt,
    CyclicCoordinates.play_valid.mono (fun z hz => ⟨hz,CyclicCoordinates.read_play z⟩), CyclicCoordinates.play_read⟩
  testGL := test_gl
  testSU := test_su

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
