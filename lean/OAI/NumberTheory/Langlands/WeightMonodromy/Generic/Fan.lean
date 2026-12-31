module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Rush
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Board
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Atlas
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Slope geometry

Fanning out the high side into a large number of disjoint slope bands:
in this way we shall amplify even quite small masses of places to cover
the whole low side. Shapes:

* early lows, at slope t;
* late low, at slope T−t;
* high sides, partitioning the slope strip [−t−3,−t+2].
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter Real Incidence

namespace Pace

variable (p : Pace)

def gauge : Incidence.Scale := ⟨p.R, exp (-p.t/2), 1, 1⟩

structure Fair : Prop where
  valid : p.gauge.Valid
  small : p.gauge.ε ≤ 1
  large : 2 ^ 100 ≤ p.R
  t : 10 ≤ p.t
  T : 4*p.t ≤ p.T
  room : p.T ≤ p.R

theorem vol : p.gauge.vol = 1 := one_mul _

end Pace

theorem Rush.fair {p : ℕ → Pace} (h : Rush p) : ∀ᶠ i in U.f, (p i).Fair := by
  have r : ∀ᶠ i in U.f, 2^100 ≤ (p i).R := by growth [h.R]
  have t : ∀ᶠ i in U.f, 10 ≤ (p i).t := by growth [h.t]
  have T : ∀ᶠ i in U.f, 4*(p i).t ≤ (p i).T := by growth [h.t,h.tT,h.T]
  filter_upwards [r,t,T,h.eT] with i hr ht hT he
  have e₁ : exp (-(p i).R) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e₂ : 1 ≤ exp (p i).R := one_le_exp_iff.mpr (by linarith)
  refine ⟨⟨hr, exp_le_exp.mpr ?_, ?_,e₁,e₂,e₁,e₂⟩,?_,hr,ht,hT,he.le⟩
  · change -(p i).R ≤ _
    linarith
  · change exp _ * (p i).R ^ _ ≤ _
    growth unfold [Pace.R] [ht]
  · change (p i).R ^ _ * exp _ ≤ _
    growth unfold [Pace.R] [ht]

namespace Pace

variable (p : Pace)

theorem Rpos : 0 < p.R := exp_pos _
theorem Jlo : p.R ≤ p.J := Nat.le_ceil _
theorem Jpos : 0 < (p.J : ℝ) := p.Rpos.trans_le p.Jlo

instance : NeZero p.J := ⟨(by exact_mod_cast p.Jpos.ne')⟩

def early : Seg := ⟨p.t,p.t+1⟩
def late : Seg := ⟨p.T-p.t,p.T-p.t+1⟩
def strip : Seg := ⟨-p.t-3,-p.t+2⟩
def step : ℝ := 5 / p.J
def band (j : Fin p.J) : Seg :=
  ⟨p.strip.lo + j.val*p.step, p.strip.lo + (j.val+1)*p.step⟩

theorem span : p.strip.span = 5 := by simp [Seg.span,strip]; ring
theorem span_band (j) : (p.band j).span = p.step := by simp [Seg.span,band]; ring
theorem step_pos : 0 < p.step := div_pos (by norm_num) p.Jpos
theorem step_mul : p.step * p.J = 5 := div_mul_cancel₀ _ p.Jpos.ne'

theorem partition : p.strip.Partition p.band := by
  have hi : p.strip.hi = p.strip.lo + p.J * p.step := by
    rw [mul_comm,p.step_mul]
    linarith [show p.strip.hi - p.strip.lo = 5 from p.span]
  have st := p.step_pos
  constructor
  · intro j
    rw [← Seg.span_pos,p.span_band]
    exact st
  · intro j
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) st.le)
    · rw [hi]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) st.le)
  · rintro x ⟨hx,hx'⟩
    let y := (x - p.strip.lo) / p.step
    have l := (le_div_iff₀ st).mp (Nat.floor_le (show 0 ≤ y from
      div_nonneg (sub_nonneg.mpr hx) st.le))
    have r := (div_lt_iff₀ st).mp (Nat.lt_floor_add_one y)
    have v : ⌊y⌋₊ < p.J := by
      rw [hi] at hx'
      rw [← Nat.cast_lt (α := ℝ)]
      apply lt_of_mul_lt_mul_right _ st.le
      linarith
    refine ⟨⟨_,v⟩, ?_⟩
    constructor <;> simp only [band] <;> linarith
  · rintro i j ⟨x,⟨a,b⟩,c,d⟩
    simp only [band] at a b c d
    apply Fin.ext
    have ij : (i.val : ℝ) < j.val + 1 := by
      apply lt_of_mul_lt_mul_right _ st.le; linarith
    have ji : (j.val : ℝ) < i.val + 1 := by
      apply lt_of_mul_lt_mul_right _ st.le; linarith
    norm_cast at ij ji
    omega

theorem project {x z : ℝ} (hx : x ∈ p.late) (hz : z ∈ Set.Icc p.T (p.T+2)) :
    x - z ∈ p.strip := by
  rcases hx with ⟨h,i⟩; rcases hz with ⟨a,b⟩
  constructor <;> simp only [late, strip] at * <;> linarith

variable {p}

theorem Fair.Jhi (h : p.Fair) : (p.J : ℝ) ≤ 2*p.R :=
  (Nat.ceil_lt_add_one p.Rpos.le).le.trans (by linarith [h.large])

variable {L : Type}

private theorem good {Q : Side L} (pos : Q.I.Pos) (h : p.R⁻¹ ≤ Q.density) : Q.Good := by
  refine ⟨pos, Finset.nonempty_iff_ne_empty.mpr (fun he => ?_)⟩
  have := (inv_pos.mpr p.Rpos).trans_le h
  simp [Side.density, he] at this

theorem Fair.low (h : p.Fair) {Q : Side L} (lo : Q.I = p.early ∨ Q.I = p.late)
    (hd : p.R⁻¹ ≤ Q.density) : p.gauge.Low Q := by
  have sc : p.t ≤ Q.I.lo ∧ Q.I.hi ≤ p.T ∧ Q.I.hi = Q.I.lo+1 := by
    rcases lo with e|e <;> rw [e] <;> simp only [early,late] <;> refine ⟨?_,?_,trivial⟩ <;> linarith [h.T,h.t]
  have sp : Q.I.span = 1 := by rw [Seg.span,sc.2.2]; ring
  have pos : Q.I.Pos := by rw [← Seg.span_pos,sp]; norm_num
  refine ⟨good pos hd, ?_,sc.2.1.trans h.room,?_,?_⟩
  · change -p.R ≤ _
    linarith [h.t,p.Rpos]
  · rw [sp]
    change _ ≤ p.R
    growth [h.large]
  · rw [p.vol,mul_one]
    change (1 / (Q.I.cost * Q.density))^2 * _ ≤ exp _
    have cl := pos.cost_lower
    rw [sp,mul_one] at cl
    growth unfold [Pace.R] [h.t,sc.1,sc.2.2,cl,hd]

theorem Fair.high (h : p.Fair) {Q : Side L}
    (hi : Q.I = p.strip ∨ ∃ j, Q.I = p.band j)
    (hd : p.R⁻¹ ≤ Q.density) : p.gauge.High Q := by
  have sc : Q.I ≤ p.strip ∧ p.R⁻¹ ≤ Q.I.span := by
    rcases hi with eq|⟨j,eq⟩
    · rw [eq,p.span]
      constructor
      · exact le_rfl
      growth [h.large]
    · rw [eq,p.span_band]
      refine ⟨p.partition.le j, ?_⟩
      growth unfold [step] [p.Rpos,p.Jpos,h.Jhi]
  have pos := Seg.span_pos.mp ((inv_pos.mpr p.Rpos).trans_le sc.2)
  have hi' : Q.I.hi ≤ -p.t+2 := sc.1.2
  refine ⟨good pos hd, ?_,?_,?_⟩
  · exact le_trans (show -p.R ≤ -p.t-3 by linarith [h.t,h.T,h.room]) sc.1.1
  · change _ ≤ p.R
    linarith [p.Rpos,h.t]
  · rw [p.vol,mul_one]
    change (1 / (Q.I.span * Q.density))^2 * _ ≤ exp _
    growth unfold [Pace.R] [hi',h.t,sc.2,hd]

def board (p : Pace) : Board :=
  ⟨p.R, Finset.univ.biUnion fun j => (p.band j).endpoints⟩

theorem marks (p : Pace) (j) : p.board.Marks (p.band j) :=
  p.board.marks_of_subset (fun _ hx => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)

theorem Fair.modest (h : p.Fair) : p.board.Modest := by
  have num : p.board.marks.card ≤ p.J * 2 := by
    refine le_trans Finset.card_biUnion_le ?_
    calc
      _ ≤ ∑ _j : Fin p.J, (2:ℕ) := Finset.sum_le_sum fun j _ => Seg.card_endpoints _
      _ = _ := by simp
  have one : 1 ≤ p.board.R := le_trans (by norm_num) h.large
  refine ⟨one, by linarith, ?_⟩
  change (p.board.marks.card : ℝ) ≤ exp (20*p.R)
  growth [num, h.Jhi, h.large]

theorem Fair.low_chart (h : p.Fair) {Q : Side L} (l : p.gauge.Low Q) :
    p.gauge.LowChart (p.board.low Q) :=
  ⟨l,h.modest.low le_rfl l.lo l.hi⟩

theorem Fair.high_chart (h : p.Fair) {Q : Side L} (l : p.gauge.High Q) :
    p.gauge.HighChart (p.board.high Q) :=
  ⟨l,h.modest.high le_rfl l.lo l.hi⟩

theorem cut {V : Type*} [Fintype V] {P : Route V L} (hs : P.toScale = p.gauge)
    (a : P.Ranged) (Q : Side L) {H : Side L} {j} (e : H.I = p.band j) :
    P.LowCut (p.board.low Q) (p.board.high H) := by
  have eq : p.board.R = P.R := by rw [hs]; rfl
  apply p.board.cut_low
  · rw [eq]
    exact a.mem_logs
  rw [e]; exact p.marks _

end Pace
end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
