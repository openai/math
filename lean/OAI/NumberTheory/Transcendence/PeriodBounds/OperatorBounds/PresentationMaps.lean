module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Split
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Representative

/-!
# More scroll operations

Pullback, also pushout-style operations and scalar shifts.

Adapted from Schanuel.Presentation Ops and Rep.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.InMat

open Matrix OAI.NumberTheory.Transcendence.Schanuel.Presentation
variable {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix Y X ℂ} {K : Subfield ℂ}

def split (k : InMat K M) (h : Inj M) : Split M := (k.exists_split h).choose

lemma split_mem (k : InMat K M) (h : Inj M) : InMat K (k.split h).mat :=
  (k.exists_split h).choose_spec

end OAI.NumberTheory.Transcendence.PeriodBounds.InMat

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.PP

open Matrix PeriodBounds
variable {X Y : Type} [Fintype X] [Fintype Y] {K : Subfield ℂ}

@[implicit_reducible]
def pullK (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) (k : InMat K M) : PP X :=
  (q.push _ (k.split h).surj).fiber

lemma sol_pullK (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) (k : InMat K M)
    (v : q.portLayout.port → ℂ) (x : X → ℂ) :
    (q.pullK M h k).Sol v x ↔ q.Sol v (M *ᵥ x) := by
  unfold pullK; rw [sol_fiber, sol_push]
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [← (k.split h).inj (e.trans ((k.split h).pad x).symm)]
  · exact fun hx => ⟨_,hx,(k.split h).pad x⟩

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.PP

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι} {X Y : Frame ι}

namespace Scroll

@[implicit_reducible]
def pull (q : Scroll m d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i))
    (k : InMats m.K M) : Scroll m d X := by
  classical
  let s i := (k i).split (h i)
  let Z : Frame ι := .mk fun i => (s i).J
  exact (q.push (Z.sum X) _ (fun i => (s i).surj) (fun i => (k i).split_mem _)).fiber

@[simp] lemma pp_pull (q : Scroll m d Y) (X M h k i) :
    (q.pull X M h k).pp i = (q.pp i).pullK (M i) (h i) (k i) := rfl

lemma Good.pull {q : Scroll m d Y} (g : q.Good) (X M h k) : (q.pull X M h k).Good :=
  (g.push ..).fiber

@[implicit_reducible]
def merge (p : Scroll m d X) (q : Scroll m d Y) (M : Mats Y X)
    (k : InMats m.K M) : Scroll m d Y :=
  (p.sum q).push Y _ (fun i => Surj.codiag (M i)) (fun i => .cols (k i) .one)

@[implicit_reducible]
def guardAlong (p : Scroll m d X) (q : Scroll m d Y) (M : Mats Y X)
    (k : InMats m.K M) : Scroll m d X :=
  (p.sum q).pull X _ (fun i => Inj.graph (M i)) (fun i => .rows .one (k i))

lemma Good.merge {p : Scroll m d X} {q : Scroll m d Y} (h : p.Good) (g : q.Good)
    (M k) : (p.merge q M k).Good := (h.sum g).push ..

lemma Good.guardAlong {p : Scroll m d X} {q : Scroll m d Y} (h : p.Good) (g : q.Good)
    (M k) : (p.guardAlong q M k).Good := (h.sum g).pull ..

end Scroll

namespace ValuationType
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- Exponential with log tolerance (on the right). -/
def coin (f : ValuationType) (x : ℝ) {δ : ℝ} (h : 0 < δ) : ℂ :=
  match f with
  | .arch => Real.exp x
  | @frost _ k => (k.round x (x+δ) (lt_add_of_pos_right x h)).choose

@[simp] lemma coin_arch (x : ℝ) {δ : ℝ} (h : 0 < δ) :
    arch.coin x h = Real.exp x := rfl

variable (f : ValuationType) (x : ℝ) {δ : ℝ}

private lemma coin_spec (h : 0 < δ) :
    f.coin x h ∈ f.K ∧ Real.exp x ≤ f.v (f.coin x h) ∧ f.v (f.coin x h) ≤ Real.exp (x+δ) := by
  cases f with
  | arch =>
    have e : arch.v (arch.coin x h) = Real.exp x := Complex.norm_of_nonneg (Real.exp_pos x).le
    exact ⟨trivial, e.ge, e.trans_le (Real.exp_le_exp.mpr (le_add_of_nonneg_right h.le))⟩
  | frost k => exact (k.round x (x+δ) (lt_add_of_pos_right x h)).choose_spec

lemma coin_mem (h : 0 < δ) : f.coin x h ∈ f.K := (coin_spec f x h).1

lemma coin_ne (h : 0 < δ) : f.coin x h ≠ 0 :=
  fun e => ((Real.exp_pos x).trans_le (coin_spec f x h).2.1).ne' (by rw [e, map_zero])

lemma log_coin (h : 0 < δ) :
    Real.log (f.v (f.coin x h)) ∈ Set.Icc x (x+δ) := by
  obtain ⟨-,hl,hu⟩ := coin_spec f x h
  have hp := (Real.exp_pos x).trans_le hl
  exact ⟨(Real.le_log_iff_exp_le hp).mpr hl, (Real.log_le_iff_le_exp hp).mpr hu⟩

end ValuationType

open Filter Topology

namespace ValuedScale
variable (m : ValuedScale ι)

def cash (s : ℝ) (i : ι) : ℂ := m.fire.coin (s / m.t i) (m.step_pos i)

lemma cash_mem (s : ℝ) (i) : m.cash s i ∈ m.K := ValuationType.coin_mem ..

lemma cash_ne (s : ℝ) (i) : m.cash s i ≠ 0 := ValuationType.coin_ne _ _ _

lemma log_cash (s : ℝ) (i) :
    Real.log (m.v (m.cash s i)) ∈ Set.Icc (s / m.t i) (s / m.t i + m.step i) :=
  ValuationType.log_coin ..

lemma tendsto_cash (s : ℝ) : Tendsto (fun i => m.t i * Real.log (m.v (m.cash s i))) m.U (𝓝 s) := by
  have t : Tendsto (fun i => s + m.t i * m.step i) m.U (𝓝 s) := by
    simpa using tendsto_const_nhds (x := s) |>.add (m.t_zero.mul m.step_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun i => ?_) (fun i => ?_)
  · exact (div_le_iff₀' (m.t_pos i)).mp (m.log_cash s i).1
  · convert mul_le_mul_of_nonneg_left (m.log_cash s i).2 (m.t_pos i).le using 1
    rw [mul_add, mul_div_cancel₀ _ (m.t_pos i).ne']

end ValuedScale

open Matrix

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.Presentation.Surj.csmul_one
    {X : Type} [Fintype X] [DecidableEq X] {c : ℂ} (h : c ≠ 0) :
    Surj (c • (1 : Matrix X X ℂ)) :=
  fun v => ⟨c⁻¹ • v, by rw [smul_mulVec, one_mulVec, smul_inv_smul₀ h]⟩

namespace Scroll

@[implicit_reducible]
def stoke (p : Scroll m d X) (c : ι → ℂ) (h : ∀ i, c i ≠ 0) (k : ∀ i, c i ∈ m.K) :
    Scroll m d X :=
  p.push X _ (fun i => .csmul_one (h i)) (fun i => .csmul (k i) .one)

@[implicit_reducible]
def shift (p : Scroll m d X) (s : ℝ) : Scroll m d X :=
  p.stoke _ (m.cash_ne s) (m.cash_mem s)

lemma Good.stoke {p : Scroll m d X} (g : p.Good) (c h k) : (p.stoke c h k).Good := g.push ..

lemma Good.shift {p : Scroll m d X} (g : p.Good) (s) : (p.shift s).Good := g.stoke ..

lemma pp_shift_arch {b : ChargeScale ι} (p : Scroll b.arch d X) (s : ℝ) (i) :
    (p.shift s).pp i = (p.pp i).shift (b.t i) s := rfl

end Scroll
end OAI.NumberTheory.Transcendence.PeriodBounds
