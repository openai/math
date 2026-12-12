module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ComplexGrading
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ChopProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Mask
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.HeightBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.LossBounds

/-!
# ComplexGrading tuning (proof)

Adapts `TuningProof` mesh choice but uses CentroidCosts for the
recovery of distance. CarryBound (suggestion 306) directly for finiteness.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison
open MeasureTheory Set

section
open SurfaceEnergy.JetCost
variable {K ι : Type} [Field K] [OperatorBounds] {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}

private lemma mask_in (x y : F.E (a.hub w X)) (s : ∀ i, Set (Fin (w.P * w.m i))) :
    ∃ z : F.E (a.hub w X), z.val = x.val.merge y.val (maskModes s (a.array.prod X)) := by
  have e : Easy (F.post (a.hub w X)) (F.post (a.hub w X)) (maskModes s (a.array.prod X)) := by
    classical
    refine ⟨.refl _, 0, Fare.of_bdd (C := 1) (.of_forall fun i => ?_)⟩
    let t : Set ((a.hub w X) i) := {j | j.1 ∈ s i}
    exact norm_mask_le t
  refine ⟨_, (e.spill_val x y).trans ?_⟩
  rw [Cell.plate_self]

private lemma stays (o : Optic F a w X) (v : Option ℝ) :
    ∃ z : F.E (a.hub w X), z.val = o.U v := by
  have step : ∃ z : F.E (a.hub w X), z.val = o.U none :=
    mask_in (a:=a) (shift o.G₀.toCell o.L) o.A.toCell _
  cases v with
  | none => exact step
  | some v =>
    obtain ⟨z,h⟩ := step
    obtain ⟨y,e⟩ := mask_in (a:=a) (shift o.D₀.toCell v) z
      (fun i => present w.mid (w.m i))
    rw [h] at e
    exact ⟨y,e⟩

private lemma payload (o : Optic F a w X) {R M : ℝ} (hR : 0 < R)
    (h : o.L ≤ M*R) (e : o.Facts) : Color.Fixed (2*M) (o.color R) where
  nonneg := div_nonneg dist_nonneg hR.le
  lip := LipschitzWith.of_dist_le_mul fun s t => by
    change dist (call o.I o.ref (s*R) / R) (call o.I o.ref (t*R) / R) ≤ _
    have k := (lipschitz_call o.I o.ref).dist_le_mul (s*R) (t*R)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at *
    rw [← sub_div, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    rwa [← sub_mul, abs_mul, abs_of_pos hR] at k
  moment := by
    have sup : ∀ᵐ z ∂(CentroidCosts.relativeScaled o.I o.ref R : Measure ℝ), |z| ≤ 2*M := by
      rw [CentroidCosts.relativeScaled_map, ae_map_iff (by fun_prop)
        (measurableSet_le (by fun_prop) measurable_const)]
      simp only [abs_div, abs_of_pos hR, div_le_iff₀ hR, CentroidCosts.relative_abs_iff]
      exact e.strip.mono (by linarith only [h])
    have q := (CentroidCosts.boundedCall _ _ sup).2.2.2
    rw [CentroidCosts.second_relativeScaled, funext (CentroidCosts.curve_relativeScaled o.I o.ref hR)] at q
    exact q

end

private lemma moment_bound {L δ : ℝ} (hL : 0 ≤ L) {u v : Color}
    (hu : Color.Fixed L u) (hv : Color.Fixed L v)
    (close : ∀ t ∈ Icc (-L) L, |u.C t - v.C t| ≤ δ) :
    |u.d ^ 2 - v.d ^ 2| ≤ 6*L*δ := by
  have left := abs_le.mp (close _ (left_mem_Icc.mpr (neg_le_self hL)))
  have area := norm_setIntegral_le_of_norm_le_const
    (f := fun t => u.C t - v.C t)
    (measure_Ioc_lt_top (μ := volume) (a := -L) (b := L)) (C := δ)
    (fun t ht => by rw [Real.norm_eq_abs]; exact close _ (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs, integral_sub hu.lip.continuous.integrableOn_Ioc
    hv.lip.continuous.integrableOn_Ioc, Real.volume_real_Ioc_of_le (neg_le_self hL),
    abs_le] at area
  rw [abs_le, hu.moment, hv.moment]
  constructor
  · linear_combination 2 * area.1 + 2 * L * left.2
  · linear_combination 2 * area.2 + 2 * L * left.1

public theorem chromatic : ComplexGrading where
  volume o v := by
    obtain ⟨z,h⟩ := stays o v
    rw [← h]
    exact ⟨_, z.liftH_vol.symm⟩
  fixed o _ _ := payload o
  compare {L ε} S hL he hs := by
    let δ := min ε (min ε (ε ^ 2) / (6*L+1))
    have hd : 0 < δ := by unfold δ; positivity
    have td : 0 < δ/3 := by positivity
    have cov : Icc (-L) L ⊆ ⋃ x ∈ S, Metric.ball x (δ/3) := by
      intro _ ht
      obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp (hs ht) _ td
      exact mem_iUnion₂.mpr ⟨x,hx,h⟩
    obtain ⟨s,hs,fin,cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) cov
    refine ⟨fin.toFinset, δ/3, by simpa, td, ?_⟩
    intro u v hu hv points
    have close t (ht : t ∈ Icc (-L) L) : |u.C t - v.C t| ≤ δ := by
      have k : -t ∈ Icc (-L) L := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
      obtain ⟨x,hx,d⟩ := mem_iUnion₂.mp (cov k)
      have p := points x (fin.mem_toFinset.mpr hx)
      rw [Metric.mem_ball, ← neg_neg x, dist_neg_neg] at d
      have a := hu.lip.dist_le_mul t (-x)
      have b := hv.lip.dist_le_mul (-x) t
      rw [dist_comm _ t] at b
      simp only [NNReal.coe_one, one_mul] at a b
      rw [← Real.dist_eq] at p ⊢
      exact (dist_triangle4 _ _ _ _).trans
        ((add_le_add (add_le_add (a.trans d.le) p) (b.trans d.le)).trans_eq (by ring))
    have sm : 6*L*δ ≤ min ε (ε^2) :=
      calc
        _ ≤ δ*(6*L+1) := by linarith only [hd]
        _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have b := (moment_bound hL hu hv close).trans sm
    refine ⟨fun t ht => (close t ht).trans (min_le_left ..), b.trans (min_le_left ..), ?_⟩
    refine le_of_sq_le_sq ?_ he.le
    refine le_trans ?_ (b.trans (min_le_right ..))
    rw [sq_sub_sq, abs_mul, sq]
    gcongr 1
    refine (abs_sub u.d v.d).trans ?_
    rw [abs_of_nonneg hu.nonneg, abs_of_nonneg hv.nonneg]
    exact le_abs_self _

open Circuit Pitch.Stock

/-!
Sidestep: adapts OrbitAsymmetry (`gate_bends`) and SpinGlassProof.
Private all import of own old solution for stage
naturality and amplified agreement, to reuse those
lemmas private in ChopProof.
-/

private theorem step {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι} {c : Pitch F} {s : c.Stock}
    {A X Y : Safe F.C.mood} (g : X ⇝ Y) (t : s.Tray) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    (table F.C c.l).gate (idG ⨷ g) (s.bends t x) =
      s.bends t (run (idG ⨷ g ⨷ idG) x) := by
  rw [bends, bends, place, place, Whole.gate_place]
  congr 1
  circuit

public theorem sideStep : SideStep := by
  intro ι _ _ F c s A B X Y op g x
  rw [op.eq, op.eq]
  refine induction (isClosed_eq (op.bend.continuous.comp ((table _ _).gate_iso _).continuous)
    (((table _ _).gate_iso _).continuous.comp op.bend.continuous)) ?_ x
  intro t y
  rw [step, op.bend.act_bends, op.bend.act_bends, step, op.bend.tail]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
