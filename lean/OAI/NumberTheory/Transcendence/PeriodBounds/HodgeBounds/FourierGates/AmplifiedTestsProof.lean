module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedTests
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ScheduleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.TuningProof

/-!
# Deterministic amplified tests (proof)
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison Puiseux Filter Topology

variable {K : Type} [Field K]

namespace HodgeEstimate

variable (c : HodgeEstimate K)

lemma pos : 0 < c.R := c.d.hR

lemma matches_level (i) : c.d.Matches i (c.level i) := ⟨rfl,rfl,rfl⟩

abbrev fmt (L : ℕ) := format c.N c.M L

lemma m_le (L) : c.M+4 ≤ c.fmt L := by unfold fmt format; omega

variable [Zoom]

lemma comb : c.r.Combinatorics c.a c.w c.amp := Zoom.arithmetic ..

lemma fit : c.r.Fit c.a c.w c.amp c.d c.M := by
  apply c.comb.fit c.liftWitness.form
  · unfold EvaluationScale.crew
    simpa only [Nat.cast_one] using c.speed.all_crew c.d.hk c.pos
  · unfold EvaluationScale.crew
    simpa only [Nat.cast_one] using Board.array_crew c.a c.d.hk c.pos

lemma tall (L : ℕ) (v) (h : |v.getD 0| ≤ L * c.R) :
    (c.wye v).Tall c.cable c.d (c.fmt L) := by
  have m := c.m_le L
  refine ⟨?_, c.fit.stage.mono m, (c.fit.size v).trans ?_, (c.fit.marks v).mono ?_⟩
  · simp; omega
  · unfold fmt format rows
    omega
  · refine (add_le_add (le_refl (c.M * c.R)) h).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ c.pos.le
    exact_mod_cast show c.M + L ≤ c.fmt L by unfold fmt format; omega

variable [ExpressionTests]

omit [Zoom] in
lemma fair (v) : (c.wye v).Fair c.cable := ExpressionTests.fair ..

lemma relabel (i p p') (h : c.r.Over c.a i p p') :
    ∃ π, c.r.Via c.a c.w c.amp i p p' π ∧
      ∀ v u, (c.test v i u).Maps p p' (Rig.fork c.a c.w i π) := by
  obtain ⟨π,g⟩ := c.comb.perm h
  refine ⟨π,g, fun v u => ?_⟩
  have e := g.change v
  refine (c.fair v).maps (e.imp fun _ => And.left)
    (e.imp fun _ h => h.2.1) (e.imp fun _ h => h.2.2) ?_ tick u
  convert g.filter v using 1
  exact funext fun _ => propext (forall_congr' fun _ => iff_comm)

lemma inert (i σ)
    (h : c.r.Gates fun g => ∀ θ, (c.a.port σ θ).Qualified (g i)) (v u) :
    (c.test v i u).Inert c.a.e c.a.S σ := by
  intro θ ψ eq
  obtain ⟨π,g,m⟩ := c.relabel i (c.a.port σ θ) (c.a.port σ ψ) (by
    refine ⟨fun j => ?_, h.imp fun _ h => h _, h.imp fun _ h => h _,
      h.imp fun _ _ _ => rfl⟩
    simp only [PrescribedBranch.port,Port.tinted,tint,mul_pow,← Circle.coe_pow,eq j])
  exact ⟨_,g.acts tick,m v u⟩

lemma cols (v) : Fintype.card (c.wye v).keel.C ≤ rows c.M :=
  (c.wye v).card.trans_le (c.fit.size v)

lemma count_le (v) : c.count v + 1 ≤ rows c.M :=
  (c.wye v).count_le.trans (c.fit.size v)

omit [ExpressionTests] in
lemma carries [NumberField K] (i s) (h : c.j.Carries i s) (v) :
    (c.wye v).Gates fun g => (s.dilate (2 ^ c.M)).Carries (g i) :=
  c.comb.carries (c.liftWitness.carries i s h) v

lemma charges [NumberField K] (ht : TagPrices) : c.Charges where
  count := c.count_le
  columns := c.cols
  tests L := by
    have h := c.fit.stage.mono (c.m_le L)
    refine Filter.Eventually.mono h.crew fun i hi v hv =>
      (c.fair v).permit.format (c.tall L v hv) hi (c.matches_level i)
  tags v i :=
    have form := c.liftWitness.form.stage.mono (show c.M ≤ tags c.M by unfold tags rows; omega)
    ht.estimate _ _ _ _ _ ((by norm_num : (1:ℝ) ≤ 2).trans c.hk) (c.cols v) form.format
  full i s h v := by
    rw [inflation, GrowthBudget.dilate_mul]
    exact (c.fair v).permit.full (c.carries i s h v) _
  relabel := c.relabel
  inertia := c.inert

namespace PacketGrid

variable [OperatorBounds] {c} (e : PacketGrid c)

omit [ExpressionTests] in
lemma scene : c.r.Scene c.a c.w c.amp e.F e.σ :=
  Zoom.scene _ _ _ _ _ _ (c.speed.cheap e.check) (cheap_array _ _)
    c.liftWitness.form.toGuard (c.liftWitness.focus _ _ e.check e.view)

omit [ExpressionTests] in
lemma report : e.optic.Report (c.a.omega e.σ) e.θ (c.r.curve c.a e.F e.σ) :=
  e.scene.report _

omit [ExpressionTests] in
lemma clean v : (c.wye v).Clean e.F.C e.ports score c.cable c.d where
  trial := e.check.trial _ c.liftWitness.powered
  east := e.check.east
  complete := by change CompleteSpace ValuationType.arch.Top; infer_instance
  rounds := rounds_exp
  stage := ⟨_, c.fit.stage⟩
  marks := ⟨_, c.fit.marks v⟩
  gates :=
    ⟨_, (c.liftWitness.focus _ _ e.check e.view).safe.mono fun i h =>
      (c.comb.safe h v).imp fun _ g => ⟨(g (e.t i)).1, (g (e.t i)).2⟩⟩

omit [ExpressionTests] in
lemma semantics (v) : (c.wye v).sem e.F.C e.ports c.cable = e.optic.U v := by
  let pump := fun (p) => c.r.pumped c.a c.w c.amp e.F e.σ p e.t
  have n : (c.wye none).sem e.F.C e.ports c.cable = e.optic.U none := by
    change (pump c.r.ceiling).val.merge (pump c.r.A).val _ = _
    unfold pump
    rw [e.scene.ceiling, e.scene.evalA e.tendsto]
    rfl
  cases v with
  | none => exact n
  | some v =>
    rw [wye,Rig.wye,LatticeExpression.sem]
    have h : ScoredGateTerm.sem e.F.C e.ports c.cable
        ((Rig.inflate c.a c.w c.amp c.r.D).bump v) = shift (pump c.r.D) v :=
      Sheet.play_bump ..
    rw [wye,Rig.wye] at n
    rw [h,n]
    unfold pump
    rw [e.scene.evalD e.θ]
    rfl

lemma total (v) : OAI.Analysis.trim e.F.b.U (e.net v) = vol (e.optic.U v) := by
  rw [← e.semantics]
  exact (c.fair v).price (e.clean v)

lemma difference v : Tendsto (fun i => e.net (some v) i - e.net none i)
    e.F.b.U (𝓝 (e.optic.read v)) := by
  apply OAI.Analysis.trim_tendsto_iff.mp
  rw [OAI.Analysis.trim_sub,e.total,e.total]
  exact e.report.calls v

lemma sound : e.Interpretation :=
  ⟨e.scene,e.clean,e.semantics,e.total,e.difference⟩

omit [Zoom] [ExpressionTests] in
lemma width (w : ℕ) (h : c.width ≤ w) : e.optic.L ≤ w * c.R := by
  refine c.liftWitness.width.trans_le ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) c.pos.le

end PacketGrid

variable [OperatorBounds] {c} {e e' : c.PacketGrid}
  {s : Finset ℝ} {τ δ ε : ℝ} {M : ℕ}

lemma net_le {v b i j} (hm : c.M ≤ M)
    (h : ∀ u, |e.reading v u i - e'.reading v u j| ≤ b) :
    |e.net v i - e'.net v j| ≤ (2 * rows M : ℝ) * b := by
  have n1 : (c.count v + 1 : ℕ) ≤ rows M :=
    (c.count_le v).trans (by unfold rows; omega)
  have n := Nat.le_of_succ_le n1
  unfold PacketGrid.net LatticeExpression.weight
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub, two_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr (by assumption)) (h _) (abs_nonneg _) (Nat.cast_nonneg _)

lemma read_le {x : ℝ} (m : Match e e' s τ) (hm : c.M ≤ M)
    (h : 4 * rows M * τ ≤ δ) (hx : x ∈ s) :
    |e.optic.read (x*c.R) - e'.optic.read (x*c.R)| ≤ δ * (c.R / c.w.P) := by
  let v := x*c.R
  obtain ⟨l,_,a,b,p⟩ := m
  apply le_of_tendsto (((e.difference v).comp a).sub ((e'.difference v).comp b)).abs
  have aux u hu := eventually_all.mpr (p u hu)
  filter_upwards [aux none (Finset.mem_insert_self ..),aux (some v) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨x,hx,rfl⟩))] with z hz hz'
  simp only [Function.comp_apply]
  rw [sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add (net_le hm hz') (net_le hm hz))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (div_nonneg c.pos.le (Nat.cast_nonneg _)))
  exact le_of_eq (by ring)

end HodgeEstimate

theorem AmplifiedTests.of_prerequisites (ht : TagPrices) : AmplifiedTests := by
  let := zoom
  let := tuning
  constructor
  · intros
    exact HodgeEstimate.charges _ ht
  · intros
    exact HodgeEstimate.PacketGrid.sound _
  · intro M w ε S he hd
    obtain ⟨s,δ,hsub,hδ,v⟩ := Tuning.sufficient w ε S (by positivity) he hd
    have p : 0 < (4 * HodgeEstimate.rows M : ℝ) := by unfold HodgeEstimate.rows; positivity
    refine ⟨s, δ / (4 * HodgeEstimate.rows M), hsub, div_pos hδ p, ?_⟩
    intro _ _ _ _ _ c e e' hm hw h
    exact v _ _ _ c.pos (e.width w hw) (e'.width w hw)
      e.report.toFacts e'.report.toFacts
      (fun _ => HodgeEstimate.read_le h hm (le_of_eq (mul_div_cancel₀ _ p.ne')))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
