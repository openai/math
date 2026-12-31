module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Band
public import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Ribbon probe for a pin cast

Use larger bracket module away from the pin band. On that band use
a single cell. Heat pivot and axis, with temperatures scaling proportionally
to exponential frequency. Exact metrics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit FieldSetup Real Fr Traj

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pivot, axis, rest. -/
def Stage.two (s : Stage p ι) (a b : ℝ) (i : ι) : ℝ :=
  if i = s.pivot then a else if i = s.axis then b else 0

lemma Stage.two_sum (s : Stage p ι) {a b : ℝ}
    (hp : s.pivot ∈ s.cell.pick) (ha : s.axis ∈ s.cell.pick)
    (hne : s.pivot ≠ s.axis) :
    ∑ i ∈ s.cell.pick, s.two a b i = a + b := by
  rw [← Finset.add_sum_erase _ _ hp]
  unfold two
  rw [ite_eq_left rfl]
  congr 1
  rw [Finset.sum_eq_single_of_mem s.axis (Finset.mem_erase.mpr ⟨hne.symm, ha⟩)]
  · rw [ite_eq_right hne.symm, ite_eq_left rfl]
  · intro i hi h
    rw [ite_eq_right (Finset.mem_erase.mp hi).1, ite_eq_right h]

namespace Cast

open Classical

variable {J : Pin} {m : Micro} {u : ℝ} (A : Cast p ι J m u)

def atBand (v : ℝ) := A.stage (J.shift p v) v

/-- Ribbon for one cell. The cell label includes the turn number
to allow continuous temperatures per label. -/
def prism (v : ℝ) : Ribbon p ι (ℤ × Stage p ι) :=
  let s := A.atBand v
  if J.On p v then ⟨s.cell.frame, s.cell.lower, [(J.shift p v, s)]⟩ else
    ⟨A.lo v, A.lo v, []⟩

lemma step_prism : StepOn A.prism (slit p) := by
  have h : StepOn A.atBand (slit p) := step_select (f := J.shift p) (g := A.stage) (step_shift ..) A.step
  refine ((((step_on A.op p).pair (step_shift J p)).pair h).pair A.lower.step).of_fiber ?_
  intro v _ v' _ he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  unfold prism
  rw [h₂,h₃,h₄,h₁]

lemma ready_on {v} (hv : v ∈ slit p) (h : J.On p v) :
    (A.atBand v).Set (A.lo v) (A.hi v) (J.cap * exp (-v)) :=
  A.ready hv h

lemma last : SubTo J.cap A.hi (fun v => (A.prism v).last) := by
  intro v hv
  dsimp only [prism]
  split
  · exact (A.ready_on hv ‹_›).bot
  · exact A.inner.mono A.le v hv

lemma first : SubTo J.cap (fun v => (A.prism v).first) A.lo := by
  intro v hv
  dsimp only [prism]
  split
  · exact (A.ready_on hv ‹_›).top
  · exact .refl _

def cell (e : ℤ × Stage p ι) : Cell p ι := e.2.cell

lemma fit (v) (hv : v ∈ slit p) : (A.prism v).Fit cell := by
  unfold prism
  split
  · exact ⟨rfl,(A.ready_on hv ‹_›).fit,rfl⟩
  · rfl

lemma based (T) (hT : T ≤ J.cap) : Ribbon.Based A.prism cell A.E.g A.E.b T :=
  ⟨A.step_prism,A.fit,A.lower.le,
   (((A.upper.mono A.le).lower.trans A.last).mono hT),
   ((A.first.trans (A.lower.mono A.le).upper).mono hT)⟩

def temp (x : Knob) (v : ℝ) (e : ℤ × Stage p ι) :=
  e.2.two (exp (v + e.1*logP p) * x.a) (exp (v + e.1*logP p) * x.b)

lemma weights {x : Knob} (hx : J.Fits x) :
    Ribbon.Weights A.prism cell x.h (temp x) := by
  refine ⟨hx.nonneg A.op, ?_, ?_⟩
  · intro e i
    unfold temp Stage.two
    split_ifs <;> fun_prop
  · intro v _
    by_cases h : J.On p v
    · rw [prism]
      simp only [ite_eq_left h]
      refine ⟨?_, List.pairwise_singleton ..⟩
      intro e he i _
      obtain rfl := List.mem_singleton.mp he
      unfold temp Stage.two
      split_ifs
      · exact ⟨mul_nonneg (exp_pos _).le hx.a_nonneg,
          (mul_le_mul_of_nonneg_right h.2 hx.a_nonneg).trans hx.a_le⟩
      · exact ⟨mul_nonneg (exp_pos _).le hx.b_nonneg,
          (mul_le_mul_of_nonneg_right h.2 hx.b_nonneg).trans hx.b_le⟩
      · exact ⟨le_rfl,hx.nonneg A.op⟩
    · constructor <;> simp [prism,h]

lemma metric_bill (x y : Knob) :
    Ribbon.bill A.prism cell (fun v a i => (temp x v a i - temp y v a i)^2) =
      J.power * ((x.a-y.a)^2 + (x.b-y.b)^2) := by
  let c := (x.a-y.a)^2 + (x.b-y.b)^2
  rw [mul_comm]
  refine (((totals_pitch_sq A.op A.short).mul c).congr ?_).eq
  intro v hv
  dsimp
  by_cases h : J.On p v
  · rw [pitch_on h]
    simp only [prism,h,ite_true,Ribbon.sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,cell]
    unfold c
    rw [add_mul,
      ← Stage.two_sum _ (A.ready_on hv h).pivot (A.ready_on hv h).axis (A.ready_on hv h).ne]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [temp, phase,Stage.two]
    split_ifs <;> ring
  · simp [pitch_off h,prism,h,Ribbon.sum]

def probe (x : Knob) : Rates.Quote A.E where
  t := x.h
  pay := Ribbon.shell A.prism cell A.E.g A.E.b x.h (temp x)

def base : ℝ :=
  Fr.rate A.E.g (fun v => (A.prism v).first) - A.E.base

variable [RibbonAPI p]

lemma cal {x : Knob} (hx : J.Fits x) :
    Ribbon.Calibrated A.prism cell A.E.g A.E.b x.h (temp x) :=
  (RibbonAPI.exactness (A.based _ hx.le)).cal (A.weights hx)

lemma probe_sq {x y : Knob} (hx : J.Fits x) (hy : J.Fits y) :
    (A.probe x).sq (A.probe y) = J.sq A.base x y := by
  unfold Rates.Quote.sq probe Traj.Env.geom
  simp only
  rw [(RibbonAPI.exactness (A.based _ le_rfl)).metric hx.le hy.le (A.weights hx) (A.weights hy),
    metric_bill]
  unfold base Pin.sq
  ring

lemma probe_norm {x : Knob} (hx : J.Fits x) :
    (A.probe x).normSq = J.sq A.base x 0 := by
  have z : temp (p := p) (ι := ι) 0 = fun _ _ _ => 0 := by
    funext v a i
    simp [temp, Stage.two,show (0 : Knob).a = 0 from rfl,show (0 : Knob).b = 0 from rfl]
  have hm := A.metric_bill x 0
  rw [z] at hm
  simp only [sub_zero] at hm
  unfold Rates.Quote.normSq probe Traj.Env.geom
  simp only
  rw [(A.cal hx).norm, hm]
  unfold base Pin.sq
  rw [show (0 : Knob).h = 0 from rfl]
  ring

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
