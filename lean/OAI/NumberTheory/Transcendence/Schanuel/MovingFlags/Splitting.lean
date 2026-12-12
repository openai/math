module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.BoundedObject
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Decay

/-!
# Splitting a filtration at a generic exponent

At a generic exponent, positive powers of the decaying scalar induce the same image and kernel
on the chosen interval. The Fitting decomposition separates the active and dormant parts.
Their lengths determine the contribution of each filtration step.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}

/-- For a suitable pair of panels, outside countably many exponents,
one has the Fitting hypotheses for fixed image and kernel and all
positive powers of the activating scalar. -/
lemma generic_fitting {p b : BoundedObject M Unit} (hp : p.Maxwell) (hb : b.Maxwell)
    (hle : p ≤ b) {c : ℝ} (hc : score.D b p ≤ algebraMap ℝ _ c) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < 1 → β ∉ E →
        ∃ i j, ∀ a, 0 < a →
          (shaft M Unit ((M.K.pow β lo).shade a)).Fitting p b i j := by
  let read (z : UltraGerm M.U ℂ) := score.D ((shaft M Unit z).push b) p
  have realized {z : UltraGerm M.U ℂ} (h : M.K.log.Sub z) :
      algebraMap ℝ _ (read z).toReal = read z :=
    realized_D ((score.D_mono (hb _ h) p).trans hc)
  obtain ⟨E,hE,const⟩ := LogScale.generic_shade (K := M.K)
    (fun z => (read z).toReal)
    (fun x y hx hy => by
      rw [← algebraMap_le_algebraMap (β := RealGerm M.U), realized (hy.mul hx), realized hx]
      exact score.D_mono (hb.monotone_factor hx hy) _)
  refine ⟨E,hE,?_⟩
  intro β lo hi hβ
  let R := M.K.pow β lo
  have hs : IntermediateScale M.K R := IntermediateScale.pow M.K lo hi
  have sub {a} (ha : 0 < a) := LogScale.shade_sub hs ha
  let f (a : ℝ) := shaft M Unit (R.shade a)
  let i (a : ℝ) := p ⊔ (f a).push b
  let j (a : ℝ) := b ⊓ (f a).pull p
  have constant {a} (ha : 0 < a) : read (R.shade a) = read (R.shade 1) := by
    rw [← realized (sub ha), ← realized (sub one_pos)]
    exact congrArg _ (const β hβ lo hi _ ha)
  have cmp {a d} (ha : 0 < a) (ad : a ≤ d) : i d = i a ∧ j d = j a := by
    have eq := (constant ha).trans (constant (ha.trans_le ad)).symm
    obtain ⟨t,ht,ht'⟩ := LogScale.shade_factor hs ad
    constructor
    · have le : i d ≤ i a := by
        unfold i f
        rw [ht']
        exact sup_le_sup le_rfl (hb.monotone_factor (sub ha) ht)
      refine score.eq_of_gap le (p := p) le_sup_left ?_
      unfold i
      rw [score.D_join, score.D_join]
      exact eq.le
    · have le : j a ≤ j d := by
        unfold j f
        rw [ht']
        exact inf_le_inf le_rfl (hp.anti_factor (sub ha) ht)
      unfold read at eq
      rw [RankAdjunction.rank, RankAdjunction.rank, score.meet, score.meet, sub_right_inj] at eq
      exact (score.eq_of_le le eq.ge).symm
  have cmp' {a} (ha : 0 < a) : i a = i 1 ∧ j a = j 1 := by
    rcases le_total 1 a with h|h
    · exact cmp one_pos h
    · exact ⟨(cmp ha h).1.symm,(cmp ha h).2.symm⟩
  refine ⟨i 1, j 1, fun a ha =>
    ⟨hle, hp _ (sub ha), hb _ (sub ha), (cmp' ha).1, (cmp' ha).2, ?_⟩⟩
  rw [← RankAdjunction.comp_push, ← shaft_mul (sub ha) (sub ha), ← LogScale.shade_add]
  exact (cmp' (add_pos ha ha)).1

/-- Ladder with fitting hypotheses at a suitable scale and depth already
chosen. -/
structure SplitFiltration (M : DigitScale ι) [MatrixLaws M] (S : LogScale M.U) (N : ℕ) where
  mid : IntermediateScale M.K S
  p : ℕ → BoundedObject M Unit
  axis : Mode → BoundedObject M Unit
  anti : Antitone p
  degree (n : ℕ) : score.length (p 0) - score.length (p n) = n
  maxwell (n : ℕ) : (p n).Maxwell
  tight (n : ℕ) : FullRegister.Tight (p n).val
  transv (n : ℕ) : p n ⊔ (p n).bar = p 0
  fitting {a} (ha : 0 < a) :
    (shaft M Unit (S.shade a)).Fitting (p N) (p 0) (axis active) (axis dormant)

namespace SplitFiltration

variable (s : SplitFiltration M S N)

lemma axes : Axes (s.p N) (s.p 0) (s.axis active) (s.axis dormant) :=
  (s.fitting one_pos).axes

lemma bar_zero : (s.p 0).bar = s.p 0 := by
  have h := le_sup_right.trans_eq (s.transv 0)
  exact h.antisymm (bar_le.mp h)

lemma bar_axes (n : ℕ) : Axes (s.p n ⊓ (s.p n).bar) (s.p 0) (s.p n) (s.p n).bar :=
  ⟨rfl,s.transv n⟩

variable (m : Mode)

lemma le_axis : s.p N ≤ s.axis m := by
  cases m
  · exact s.axes.low
  · exact s.axes.symm.low

lemma axis_le : s.axis m ≤ s.p 0 := by
  cases m
  · exact s.axes.high
  · exact s.axes.symm.high

lemma axis_maxwell : (s.axis m).Maxwell := by
  have h := shaft_small Unit (LogScale.shade_sub s.mid one_pos)
  cases m
  · rw [← (s.fitting one_pos).image_eq]
    exact (s.maxwell _).sup ((s.maxwell _).push h)
  · rw [← (s.fitting one_pos).kernel_eq]
    exact (s.maxwell _).inf ((s.maxwell _).pull h)

lemma reaches {a} (ha : 0 < a) :
    (shaft M Unit (m.shade S a)).Reaches (s.p N) (s.axis m) := by
  cases m
  · exact (s.fitting ha).reach
  · rw [shade, shaft_one]
    exact .one (s.le_axis _)

lemma kill {z : UltraGerm M.U ℂ} (hz : m.Noise M.K S z) :
    (shaft M Unit z).push (s.axis m) ≤ s.p N := by
  cases m
  · exact ((shaft M Unit z).push_mono (s.axis_le active)).trans
      (tight_kill (s.tight _) (s.tight _) hz)
  · obtain ⟨a,ha,y,hy,rfl⟩ := LogScale.Good.factor_shade hz
    have h := (hy.stepDn s.mid.lower).toLow.toSub
    rw [shaft_mul h (LogScale.shade_sub s.mid ha), RankAdjunction.comp_push]
    exact ((shaft M Unit y).push_mono (s.fitting ha).kills).trans (s.maxwell _ _ h)

/-- Degree on one of the axes. -/
def row (n : ℕ) : BoundedObject M Unit :=
  s.p n ⊓ s.axis m

lemma row_anti : Antitone (s.row m) := fun _ _ h => inf_le_inf (s.anti h) le_rfl

lemma row_high (n : ℕ) : s.row m n ≤ s.axis m := inf_le_right

lemma row_low {n : ℕ} (hn : n ≤ N) : s.p N ≤ s.row m n :=
  le_inf (s.anti hn) (s.le_axis _)

lemma row_zero : s.row m 0 = s.axis m :=
  inf_eq_right.mpr (s.axis_le _)

lemma row_maxwell (n : ℕ) : (s.row m n).Maxwell :=
  (s.maxwell _).inf (s.axis_maxwell _)

lemma rows {n : ℕ} (hn : n ≤ N) :
    Axes (s.p N) (s.p n) (s.row active n) (s.row dormant n) :=
  (s.fitting one_pos).axes_of_self (s.anti hn) (s.anti (Nat.zero_le _))
    (s.maxwell _ _ (LogScale.shade_sub s.mid one_pos))

/-! ## Measurement the rows -/

def toll (n : ℕ) : RealGerm M.U :=
  score.length (s.axis m) - score.length (s.row m n)

lemma toll_zero : s.toll m 0 = 0 := by
  rw [toll, s.row_zero, sub_self]

lemma toll_nonneg (n : ℕ) : 0 ≤ s.toll m n :=
  sub_nonneg.mpr (score.mono (s.row_high ..))

lemma toll_mono : Monotone (s.toll m) :=
  fun _ _ h => sub_le_sub_left (score.mono (s.row_anti m h)) _

lemma tolls {n : ℕ} (hn : n ≤ N) :
    s.toll active n + s.toll dormant n = n := by
  rw [toll, toll, ← add_sub_add_comm,
    ← score.valn, ← score.valn (s.row _ n), s.axes.inf, s.axes.sup,
    (s.rows hn).inf, (s.rows hn).sup, add_sub_add_right_eq_sub, s.degree]

/-- Active cost schedule. -/
def cost (n : ℕ) : ℝ := (s.toll active n).toReal

lemma active_cost {n : ℕ} (hn : n ≤ N) :
    s.toll active n = algebraMap ℝ _ (s.cost n) := by
  have h : s.toll active n ≤ algebraMap ℝ _ (n : ℝ) := by
    rw [map_natCast, ← s.tolls hn]
    exact le_add_of_nonneg_right (s.toll_nonneg ..)
  unfold cost
  rw [toll, ← score.gap (s.row_high ..)] at h ⊢
  exact (realized_D h).symm

lemma dormant_cost {n : ℕ} (hn : n ≤ N) :
    s.toll dormant n = algebraMap ℝ _ ((n : ℝ) - s.cost n) := by
  rw [map_sub, map_natCast, ← s.active_cost hn, ← s.tolls hn, add_sub_cancel_left]

lemma cost_zero : s.cost 0 = 0 :=
  (algebraMap ℝ (RealGerm M.U)).injective
    (by rw [← s.active_cost (Nat.zero_le _), s.toll_zero, map_zero])

lemma inc_le {n : ℕ} (hn : n < N) :
    s.cost (n+1) - s.cost n ≤ 1 := by
  have h := s.toll_mono dormant (Nat.le_succ n)
  rw [s.dormant_cost hn.le, s.dormant_cost hn, algebraMap_le_algebraMap,
    Nat.cast_succ] at h
  linarith

lemma inc_lower {n : ℕ} (hn : n < N)
    {t : UltraGerm M.U ℂ} (ht : M.K.log.Sub t) :
    score.D ((shaft M Unit (t * S.shade 1)).push (s.p n)) (s.p (n+1))
      ≤ algebraMap ℝ _ (s.cost (n+1) - s.cost n) := by
  have hs := LogScale.shade_sub s.mid one_pos
  have ha := (s.fitting one_pos).active (s.anti hn.le) (s.anti (Nat.zero_le n))
    (s.maxwell _ _ hs)
  have h : (shaft M Unit (t * S.shade 1)).push (s.p n) ≤ s.row active n :=
    ((s.maxwell _).monotone_factor hs ht).trans (le_sup_right.trans_eq ha)
  have h' : s.row active (n+1) ≤ s.p (n+1) := inf_le_left
  refine (score.D_mono h _).trans ((score.D_anti h' _).trans_eq ?_)
  rw [score.gap (s.row_anti active (Nat.le_succ n)), map_sub,
    ← s.active_cost hn, ← s.active_cost hn.le, toll, toll, sub_sub_sub_cancel_left]

/-! ## Endpoints and rows on many slots -/

def foot := s.p N ⊓ (s.p N).bar

lemma foot_maxwell : s.foot.Maxwell :=
  (s.maxwell _).inf (maxwell_bar (s.maxwell _))

variable (I : Type) [Fintype I] [DecidableEq I]

abbrev A := s.foot.repeatAt I
abbrev B := (s.p 0).repeatAt I
abbrev P := (s.p N).repeatAt I
abbrev W := (s.axis m).repeatAt I

lemma axesW : Axes (s.P I) (s.B I) (s.W active I) (s.W dormant I) :=
  axes_repeat s.axes

lemma axesP : Axes (s.A I) (s.B I) (s.P I) (s.P I).bar := by
  rw [repeat_bar]
  exact axes_repeat (s.bar_axes N)

lemma barB : (s.B I).bar = s.B I := by
  rw [repeat_bar, s.bar_zero]

lemma maxP : (s.P I).Maxwell :=
  Maxwell.lineup (fun _ => s.maxwell _)

lemma leW : s.P I ≤ s.W m I :=
  repeat_mono (s.le_axis _)

lemma highW : s.W m I ≤ s.B I :=
  repeat_mono (s.axis_le _)

lemma sweep {a} (ha : 0 < a) : (shaft M I (m.shade S a)).Reaches (s.P I) (s.W m I) :=
  reaches_repeat (s.reaches _ ha)

variable {I} {J : Type} [Fintype J] [DecidableEq J]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma pushP (hg : M.Small g) : (wire M g).push (s.P I) ≤ s.P J :=
  (s.maxwell _).repeat_push_le hg

lemma pushW (hg : M.Small g) : (wire M g).push (s.W m I) ≤ s.W m J :=
  (s.axis_maxwell _).repeat_push_le hg

def rowsAt (e : I → ℕ) : BoundedObject M I :=
  lineup (fun i => s.row m (e i))

lemma maxRows (e : I → ℕ) : (s.rowsAt m e).Maxwell :=
  Maxwell.lineup (fun i => s.row_maxwell m (e i))

lemma lowRows {e : I → ℕ} (he : ∀ i, e i ≤ N) : s.P I ≤ s.rowsAt m e :=
  lineup_mono (fun i => s.row_low _ (he i))

lemma highRows (e : I → ℕ) : s.rowsAt m e ≤ s.W m I :=
  lineup_mono (fun i => s.row_high m (e i))

lemma rowsAt_eq (e : I → ℕ) : s.rowsAt m e = lineup (fun i => s.p (e i)) ⊓ s.W m I :=
  (lineup_inf ..).symm

lemma zeroRows : s.rowsAt m (fun _ : I => 0) = s.W m I := by
  unfold rowsAt
  beta_reduce
  rw [s.row_zero]
  rfl

lemma lengthRows (e : I → ℕ) :
    score.length (s.W m I) - score.length (s.rowsAt m e) = ∑ i, s.toll m (e i) := by
  rw [W, repeatAt, rowsAt, lineup_length, lineup_length, ← Finset.sum_sub_distrib]
  rfl

/-- Entrywise criterion on an axis. -/
lemma pushRows {e : I → ℕ} {f : J → ℕ} (hf : ∀ j, f j ≤ N) (hg : M.Small g)
    (h : ∀ j i, e i < f j → m.Noise M.K S (g j i)) :
    (wire M g).push (s.rowsAt m e) ≤ s.rowsAt m f := by
  refine wire_lineup (fun i j => ?_)
  rcases lt_or_ge (e i) (f j) with hlt|hle
  · exact ((shaft M Unit (g j i)).push_mono (s.row_high ..)).trans
      ((s.kill _ (h j i hlt)).trans (s.row_low _ (hf j)))
  · exact (s.row_maxwell m (e i) _ (hg j i)).trans (s.row_anti m hle)

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
