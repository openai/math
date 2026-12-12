module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ExternalMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LabelDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed

/-!
# Minting

Given field estimates and the grid, deposits are solvent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix SurfaceMetric Arena LimitStates Filter OAI.NumberTheory.Transcendence.Schanuel Circuit MovingFlags ArithmeticLayout ShearCalibration

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

def MarkedLines.SmallArea (P : MarkedLines T) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u (s : HyperbolicMarking P u),
    ∃ g, Fits .hyp s.p g ∧ g.area.real Set.univ ≤ C

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

def chime (I : Type) [Finite I] (W : Square B t) : Note B I :=
  fun j K => (StateSpace.cfamily fun _ => W.raw (0,0) j).restrict (K.all _)

section Marker

variable [B.VanishingBatch] [FullBand.Core] [AmbientSpace.AmbientFacts] [StateSpace.CoreFacts]
  {W : Square B t} {I : Type} [Finite I]

lemma chime_played {k : LogScale B.U} (tr : B.Trace k) (h : (W.raw (0,0)).Good)
    (step : (FullBand.cfamily fun _ : I => W.node (0,0)).StepAt 0) :
    IsExternalMark k t (chime I W) :=
  (BandFamily.Shows.cfamily fun _ => h.live.shows).playedBack tr step

end Marker

namespace ArchChart

variable [B.VanishingBatch] [∀ j, (B.arena j).Spry]
  [Vec.Variations] [StateSpace.ContragredientLaw] [StateSpace.IntegerLaw]
  [StateSpace.TensorFacts] [StateSpace.CoreFacts] [StateSpace.ComplexFacts] [Vec.MoreSpeed]

variable {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}
  {E : ArchChart b} {N : ℕ} {W : Square B t}
  (glue : ∀ j (x y : I → ComplexState (B.arena j) t Unit), (StateSpace.cfamily x).ctensor (StateSpace.cfamily y) =
    StateSpace.cfamily (Sum.elim x y))

include glue

lemma Plays.hit (h : E.Plays N) {j : α} (c : SectorCharges N W j)
    {D : ℝ} (hs : ShearBound (W.raw (0,0) j) (W.raw (0,0) j) D)
    (K : Region) (hot : Bool) (n : (b.bell hot).Name) (x : P.Y) (hx : x ∈ P.landing)
    (rev : Bool) (i : I) :
    let y := E.deposit W j K x ⊠ chime I W j K
    dist (run (duet hot (tip hot (pluck rev i ((b.bell hot).note n x)))) y) y ≤
      (Fintype.card I * D) * E.gauge hot n x := by
  obtain ⟨q,S,hf⟩ := Vec.Variations.frame (h.pos x)
  refine (duet_cost K _ _ _ _ rfl rfl (StateSpace.lipschitz_restrict _) (fun _ _ => StateSpace.restrict_wire_int ..)
    hot rev i _).trans ?_
  rw [h.cp_frame c x hf, mul_assoc]
  refine impact_bound (glue j) (fun _ _ _ => Vec.MoreSpeed.atA.family_move _) hs
    (h.tones _ hx hot n) (by ext; simp) hf (h.antipodal x) _ ?_ _ _
  intro r hr
  rw [Function.comp_apply,hr]; rfl

variable [Vec.Speed] [FullBand.Core] [AmbientSpace.AmbientFacts]

theorem Plays.solvent
    (fe : Vec.FieldEstimate)
    (h : E.Plays N)
    (small : P.SmallArea)
    {k : LogScale B.U} (tr : B.Trace k)
    {Q : PairGauge} (hq : Vec.Matches Q)
    (lb : Vec.LineBudget Q k N W B.U)
    (good : (W.raw (0,0)).Good)
    (step : (FullBand.cfamily fun _ : I => W.node (0,0)).StepAt 0) :
    E.Solvent k t (E.deposit W) (chime I W) := by
  refine ⟨fun _ _ _ => StateSpace.caps_restrict _ _, chime_played tr good step, ?_⟩
  obtain ⟨C,e,hC,he,bud⟩ := fe hq lb (Fintype.card I)
  obtain ⟨R,hR,gown⟩ := small
  filter_upwards [eventually_ge_atTop C,
      eventually_ge_atTop (Fintype.card I * (200 * t.width))] with d hdc hdm ε hε
  filter_upwards [bud, coins lb, good.maxwell, good.localized,
      he.eventually (gt_mem_nhds (div_pos hε hR))]
      with j bj cj mx l hei K
  refine
    { caps := fun _ => StateSpace.caps_restrict _ _
      mark := StateSpace.caps_restrict _ _
      change := fun _ _ _ => h.deposit_change cj ..
      lip := ?_
      price := ?_
      hit := ?_ }
  · intro u s
    obtain ⟨g,hg,-⟩ := gown u s
    have hk := tr.pos j
    exact ((h.bill s hg bj le_rfl).finite K).1.weaken (by gcongr)
  · intro u s
    obtain ⟨g,hg,hgr⟩ := gown u s
    refine ((h.bill s hg bj le_rfl).finite K).2.trans ?_
    have hp := div_pos (tr.log_pos j) (tr.pos j)
    have hj : e j ≤ ε/R * (Real.log (k.height j) / k.height j) := ((div_lt_iff₀ hp).mp hei).le
    refine (mul_le_mul hj hgr MeasureTheory.measureReal_nonneg
      (mul_nonneg (div_pos hε hR).le hp.le)).trans ?_
    rw [mul_right_comm, div_mul_cancel₀ ε hR.ne']
  · intro hot n x hx rev i
    exact (h.hit glue cj (Vec.Speed.atA.localized_shear mx l) K hot n x hx rev i).trans
      (mul_le_mul_of_nonneg_right hdm (gauge_nonneg ..))

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
