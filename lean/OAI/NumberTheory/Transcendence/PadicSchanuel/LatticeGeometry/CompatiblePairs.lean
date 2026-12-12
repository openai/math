module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.MergeCosts
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PresentationEstimates
import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ScalarShifts
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius

/-!
# Compatible archimedean and local lattice presentations

A common arithmetic presentation, with a bound on its cost, realizes the two
families of lattices. Compatibility is closed under the lattice operations
and permitted linear maps.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

open ShiftedLattice Topology

/-- Local environments. -/
abbrev localEnvironment (d : PairedEvaluations u s) (i : f.I) : ValuedEnvironment ℕ where
  U := cloud
  eps := j.T (f.n i)
  eps_pos := j.T_pos _
  eps_zero := j.T_small _
  t := j.T (f.n i)
  t_le _ := le_rfl
  price := d.lamp.price i
  side _ := .east

variable [Sound] [ValuedLatticeLaws]

abbrev ArchimedeanLattices (j : CalibrationProblem p) (f : SelectedScales j.plan) (X : Rack) :=
  ∀ i : f.I, Floor (f.env i ()) (X (f.n i))
abbrev LocalLattices (d : PairedEvaluations u s) (X : Rack) :=
  ∀ i : f.I, ValuedRegisterLattice (localEnvironment d i) (X (f.n i))

/-- Compatibility, phase-independent at seed level. -/
def Compat (d : PairedEvaluations u s) (x : ArchimedeanLattices j f X) (y : LocalLattices d X) : Prop :=
  ∃ t : Bundle X, Funded j f X X t ∧
  ∀ᶠ i in f.V, ∃ v w,
    x i = Rep.lat v ∧ y i = ValuedPresentation.lat w ∧
    (∀ b, evalA s i b t = v.pp b) ∧
    ∀ a b, evalP d a i b t = w.pp b

variable {x x' : ArchimedeanLattices j f X} {y y' : LocalLattices d X}

lemma Compat.sup (h : Compat d x y) (k : Compat d x' y') :
    Compat d (fun i => x i ⊔ x' i) (fun i => y i ⊔ y' i) := by
  obtain ⟨t,ft,tStep⟩ := h
  obtain ⟨r,fr,rStep⟩ := k
  refine ⟨_,ft.join fr,?_⟩
  filter_upwards [tStep,rStep] with i hi ki
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  obtain ⟨v',w',vx',wy',vr,wr⟩ := ki
  rw [vx,wy,vx',wy', ← Lat.merge_one, ← ValuedLattice.merge_one, ← Rep.merge_lat, ← ValuedPresentation.merge_lat]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_merge, vt, vr, Laurent.run_one]
    rfl
  · unfold evalP at *
    rw [ArithmeticPresentation.eval_merge, wt, wr, Laurent.run_one]
    rfl

lemma Compat.inf (h : Compat d x y) (k : Compat d x' y') :
    Compat d (fun i => x i ⊓ x' i) (fun i => y i ⊓ y' i) := by
  obtain ⟨t,ft,tStep⟩ := h
  obtain ⟨r,fr,rStep⟩ := k
  refine ⟨_,ft.meet fr,?_⟩
  filter_upwards [tStep,rStep] with i hi ki
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  obtain ⟨v',w',vx',wy',vr,wr⟩ := ki
  rw [vx,wy,vx',wy', ← PhA.meet, ← PhP.meet]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_meet, vt, vr]
    rfl
  · unfold evalP at *
    rw [ArithmeticPresentation.eval_meet, wt, wr]
    rfl

lemma Compat.gate (h : Compat d x y) (M : FixedLaurentProgram X) (hm : ∀ n b, Onto (M n b))
    (hc : M.HasUniformCost j f)
    (ha : ∀ᶠ i in f.V,
      (x i).push _ _ (fun b => (hm (f.n i) b).run (arch j f i b) (s.z i b)) = x' i)
    (hp : ∀ i, (y i).push _ _
      (fun b => (hm (f.n i) b).run (d.lamp.π i b) (d.point false i b)) = y' i)
    (same : ∀ a i b, Laurent.run (d.lamp.π i b) (d.point a i b) (M (f.n i) b) =
      Laurent.run (d.lamp.π i b) (d.point false i b) (M (f.n i) b)) :
    Compat d x' y' := by
  obtain ⟨t,ft,tStep⟩ := h
  refine ⟨_,ft.gate M hm hc,?_⟩
  filter_upwards [tStep,ha] with i hi ai
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  rw [← ai, ← hp, vx, wy, ← Rep.push_lat, ← ValuedPresentation.push_lat]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_push, vt]
    rfl
  · unfold evalP at *
    simp only [ArithmeticPresentation.eval_push, wt, same a]
    rfl

omit [HasFullValueGroup] [Sound] [ValuedLatticeLaws] in
private lemma tipped_limit (j : CalibrationProblem p) (t : ℝ) (n) :
    Tendsto (j.tipped t n) cloud (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (j.tipped_close t n)
    (by simpa only [zero_div] using (j.plan.t_small n).div_const 2)

lemma Compat.shift (h : Compat d x y) (t : ℝ) :
    Compat d (fun i => shift (x i) t) (fun i => shift (y i) t) := by
  have hm : ∀ n b, Onto ((j.reward t n b).val • (1 : Matrix (X n b) (X n b) (Laurent Key))) := by
    intro n b
    exact Onto.of_inverse ((j.reward t n b)⁻¹.val • 1) (by simp [smul_smul])
  apply h.gate _ hm
  · intro ε hε
    refine .of_forall fun i => .of_forall fun b => ?_
    simp only [CalibrationProblem.reward_val]
    exact (Laurent.Paid.one.shift _).mono (j.common_pos hε ..).le
  · refine .of_forall fun i => PhA.scalar _ (s.rewardArch t i) ?_ (fun b => ?_) _
    · change Tendsto (fun b => j.plan.t _ b * _) _ _
      simpa only [s.log_reward] using tipped_limit j t (f.n i)
    · rw [Laurent.run_smul, s.eval_reward, Laurent.run_one]
  · refine fun i => PhP.scalar _ (d.rewardLoc t i) ?_ (fun b => ?_) _
    · change Tendsto (fun b => j.T _ b * _) _ _
      simpa only [d.log_reward] using tipped_limit j t (f.n i)
    · rw [Laurent.run_smul, d.eval_reward, Laurent.run_one]
  · intros
    simp only [Laurent.run_smul, d.eval_reward, Laurent.run_one]

omit [Sound] [ValuedLatticeLaws] in
lemma compat_origin (d : PairedEvaluations u s) (X : Rack) :
    Compat d (X := X) (fun _ => origin _ _) (fun _ => originₚ _ _) := by
  refine ⟨_,funded_pulse j f
    (.atom (fun _ _ => 0) (by simpa using Plan.Budget.zero)),?_⟩
  refine .of_forall fun i => ⟨Rep.origin .., ValuedPresentation.origin .., rfl,rfl,
    fun b => ?_,fun a b => ?_⟩
  · simp only [evalA, ArithmeticPresentation.eval_leaf, pulse_eval, ← Gen.wire_pulse]
    rfl
  · simp only [evalP, ArithmeticPresentation.eval_leaf, pulse_eval, ← Gen.wire_pulse]
    rfl

lemma Compat.clip (h : Compat d x y) (R : ℝ) :
    Compat d (fun i => clip (x i) (origin ..) R) (fun i => clip (y i) (originₚ ..) R) :=
  (h.inf ((compat_origin ..).shift R)).sup ((compat_origin ..).shift (-R))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
