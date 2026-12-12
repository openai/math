module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierArray
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CellArrayOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranchOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateAmplificationOps
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization

/-!
# Two-level array after acting on the baseline by a beacon

Uses Schanuel.Winding and OperatorBounds/VolumeComparison infrastructure, as in FanOps.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch Window ShiftedLattice Circuit Filter Topology Matrix VolumeComparison

variable {K ι : Type} [Field K] {F : Pod ι} [OperatorBounds] {X : Reg ι}

namespace Pod

variable {x x' : F.E X}

lemma ok_cell (y : F.H X) : F.ok y.toCell := ⟨_,rfl⟩

lemma ok.sup (h : F.ok x) (h' : F.ok x') : F.ok (x ⊔ x') := by
  obtain ⟨y,rfl⟩ := h; obtain ⟨y',rfl⟩ := h'; exact ⟨y ⊔ y',rfl⟩

lemma ok.inf (h : F.ok x) (h' : F.ok x') : F.ok (x ⊓ x') := by
  obtain ⟨y,rfl⟩ := h; obtain ⟨y',rfl⟩ := h'; exact ⟨y ⊓ y',rfl⟩

lemma ok.shift (h : F.ok x) (s : ℝ) : F.ok (shift x s) := by
  obtain ⟨y,rfl⟩ := h; exact ⟨ShiftedLattice.shift y s,rfl⟩

lemma ok.pushes (hx : F.ok x) {m} (h : Pushes x x' m) : F.ok x' := by
  rw [ok, Zone.mem_range_toCell] at hx ⊢
  exact hx.of_pushes h

lemma echo_cell (d : Reg ι) (y : F.H X) :
    (F.echo d y).toCell = copies d y.toCell :=
  Zone.toCell_pack ..

lemma pushes (g : Mov (F.safe X) (F.safe X)) (y : F.H X) :
    Pushes y.toCell (g.act F.C y).toCell g.mat :=
  ⟨.refl _, g.surj, rfl⟩

end Pod

namespace PrescribedBranch

variable {a : PrescribedBranch K} {w : Board ι} {ω : Circle} {θ : Spin}
variable {f f' : Spin → F.H X} {y y' : F.H (a.hub w X)}

lemma lantern_const (x : F.H X) :
    a.FourierArray F w ω θ (fun _ => x) (a.repeatHub F w x) := by
  unfold FourierArray repeatHub
  rw [Pod.echo_cell, Pod.echo_cell]
  apply fan_const
  exact (F.echo_cell a.array x) ▸ Pod.ok_cell (F.echo _ x)

lemma FourierArray.sup (h : a.FourierArray F w ω θ f y) (k : a.FourierArray F w ω θ f' y') :
    a.FourierArray F w ω θ (fun t => f t ⊔ f' t) (y ⊔ y') := by
  simp only [FourierArray, Zone.toCell_sup]
  exact Fan.sup h k fun _ _ => Pod.ok.sup

lemma FourierArray.inf (h : a.FourierArray F w ω θ f y) (k : a.FourierArray F w ω θ f' y') :
    a.FourierArray F w ω θ (fun t => f t ⊓ f' t) (y ⊓ y') := by
  simp only [FourierArray, Zone.toCell_inf]
  exact Fan.inf h k fun _ _ => Pod.ok.inf

lemma FourierArray.shift (h : a.FourierArray F w ω θ f y) (s : ℝ) :
    a.FourierArray F w ω θ (fun t => shift (f t) s) (shift y s) := by
  simp only [FourierArray, Zone.toCell_shift]
  exact Fan.shift h _ fun _ k => k.shift _

lemma FourierArray.unique (h : a.FourierArray F w ω θ f y) (k : a.FourierArray F w ω θ f y')
    (hn : Cheap F.W.toPace w.all) (hd : Cheap F.W.toPace a.array) : y = y' :=
  Zone.isometry_toCell.injective (Fan.unique h k hn hd)

variable {σ : K →+* ℂ} {g : Fleet Bool K X} {c : ℝ}

omit [OperatorBounds] in
private lemma trace (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i)) (t : ι → Spin)
    {i} (hi : a.Sturdy σ (F.b.t i) c (g i)) :
    (a.port σ (t i)).Traces (g i) (hereGL (a.play F.b σ t X g) i) :=
  pilot_spec (m := F.b.arch) (p := fun i => a.port σ (t i)) (A := g)
    (h.mono fun _ k => (k _).1) (hi _).1.qualified

variable (a F σ g) in
private abbrev mat (i : ι) (θ : Spin) :=
  hereGL (a.play F.b σ (fun _ => θ) X g) i

omit [OperatorBounds] in
private lemma mat_trace (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i))
    {i} (hi : a.Sturdy σ (F.b.t i) c (g i)) (θ : Spin) :
    (a.port σ θ).Traces (g i) (mat F a σ g i θ) :=
  trace h (fun _ => θ) hi

private lemma mat_push (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i)) (t : ι → Spin)
    (x : F.H X) :
    Pushes x.toCell (a.actionAt F σ g x t).toCell (fun i => (mat F a σ g i (t i)).val) :=
  (Pod.pushes ..).congr' (fun _ => .of_right (Units.mul_inv _)) (h.mono fun _ hi =>
    (trace h t hi).2.1.trans (mat_trace h hi _).2.1.symm)

omit [OperatorBounds] in
private lemma mat_floats (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i)) (t : ι → Spin) :
    BoundedSurj F.W.thermalScale X X (fun i => (mat F a σ g i (t i)).val) c := by
  refine ⟨.refl _, fun d hd => h.mono fun i hi => ?_, _, fun _ => Units.mul_inv _,
    fun d hd => h.mono fun i hi => ?_⟩
  · dsimp only
    rw [(mat_trace h hi _).2.1]
    exact ValuationType.on_arch.mp ((hi _).1.mono (F.b.t_pos _) hd.le).1.cost
  · dsimp only
    rw [(mat_trace h hi _).2.2]
    exact ValuationType.on_arch.mp ((hi _).1.mono (F.b.t_pos _) hd.le).2.cost

variable (ha : FourierAmplification)

private lemma prism_push (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i)) (t : ι → Spin) :
    Pushes y.toCell (a.actionAt F σ (a.amp ha w g) y t).toCell
      (fun i => Pump.prism (fun l j =>
        (mat F a σ g i (a.ang w (a.omega σ) (t i) i l j)).val)) := by
  have k : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (a.amp ha w g i) :=
    h.mono fun _ hi => hi.beacon ha _
  refine (Pod.pushes ..).congr' (fun i => .of_right (mul_nonsing_inv _ ?_))
    (h.mono fun i hi => ((trace k t (hi.beacon ha _)).2.1).trans ?_)
  · rw [(ha _ _ _ _ _ a.prim).det]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
  · rw [amp_eval ha w _ _ (hi (t i)).1.1.abs]
    exact congrArg Pump.prism (funext fun _ => funext fun _ => (mat_trace h hi _).2.1.symm)

/-- Evaluating a pumped endpoint really produces the two-level array of
original endpoint readings at the limiting phases. -/
lemma FourierArray.act
    (h : ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i))
    (hf : ∀ z, Fluid F.b.U (a.actionAt F σ g z))
    {t : ι → Spin} (ht : Tendsto t F.b.U (𝓝 θ))
    (hy : a.FourierArray F w (a.omega σ) θ f y) :
    a.FourierArray F w (a.omega σ) θ
      (fun s => a.actionAt F σ g (f s) (fun _ => s))
      (a.actionAt F σ (a.amp ha w g) y t) := by
  let M (i) (l) (j) := (mat F a σ g i (a.ang w (a.omega σ) (t i) i l j)).val
  refine Fan.pushes hy M (b := c) (fun _ _ => mat_floats h _)
    (fun l j => ?_) (prism_push ha h t)
    (fun _ _ _ _ hp hu => hu.pushes hp)
  simp only
  rw [← (hf _).agrees (a.ang_tendsto w _ _ ht l j)]
  exact mat_push h _ _

end PrescribedBranch
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
