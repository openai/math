module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.ReadInput
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.PPTerm.CostTopology

/-! Marked and specialization inputs together. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader

open ArithmeticIntersections Arith Filter Topology

variable {R S S' : Arith} {v : S.Place} (r : Reader R v) (d : ℝ)
variable {C : Ac.{0}} {V : C → Type} {I : Type} {X : C} (F : AF C R.B)

/-- Concrete play length at a reader. -/
def play (t : PPTrial V I X) (x : ∀ Y, V Y → Sb (R.gen (F Y))) (age : I → ℝ) : ℝ :=
  r.e.trialLen v.canSpec (r.c*d) (F.seq r.i.bundleAF) t
    (fun i => r.i.g.sub (x _ i)) (fun i => r.c * age i)

theorem continuous_play [RankQuotients.{0}] [ChamberGrade] [EvalRank] [v.canSpec.Good]
    (t : PPTrial V I X) (age) : Continuous (fun x => r.play d F t x age) :=
  Place.Eval.continuous_trialLen v.canSpec _ _ continuous_const continuous_const
    (fun _ _ => r.isometry_sub.continuous.comp
      ((continuous_apply _).comp (continuous_apply _)))
    (fun _ => continuous_const)

def cuts (y : ∀ Y, V Y → Input (F Y)) : ∀ Y, V Y → Sb (R.gen (F Y)) :=
  fun Y i => (y Y i).cut

theorem dense_cuts [R.IsDense] : DenseRange (cuts (V := V) F) :=
  DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => denseRange_input _))

def castTerm (t : PPTrial V I X) (y : ∀ Y, V Y → Input (F Y))
    {J : Type} (m : I → J) : PPTerm (fun _ => J) (F X) :=
  replace F (fun i => i.elim (fun j => .map (y _ j).f .top) (fun j => .var (m j))) t

theorem play_eq [RankQuotients.{0}] [ChamberGrade] [EvalRank] [v.canSpec.Good] [TraceKit S]
    (t : PPTrial V I X) (y) (age)
    {J : Type} (m : I → J) (h : ∀ {X}, J → (r.sys d).pred X)
    (hh : ∀ X i, h (m i) = (r.screen d).mark X (age i)) :
    r.play d F t (cuts F y) age = (r.sys d).len ((castTerm F t y m).eval h) := by
  rw [play,Place.Eval.trialLen_eq_len_trial, castTerm, eval_replace]
  refine congrArg (r.sys d).len.val ?_
  change t.eval (S := (r.sys d).toRawPP.pull F)
    (fun j => j.elim (fun i => r.sp d (y _ i).cut) (fun i => (r.screen d).mark _ (age i))) = _
  congr 1
  funext Y i; cases i with
  | inl j => exact r.sp_cut d (y _ j)
  | inr j => exact (hh _ j).symm

theorem Match.play [R.IsDense] [RankQuotients.{0}] [ChamberGrade] [RangeAPI] [EvalRank]
    [SlopeTensor S] [SlopeTensor S'] {v' : S'.Place} [v.canSpec.Good] [v'.canSpec.Good]
    {r : Reader R v} {s : Reader R v'} (h : Match r s) (d : ℝ)
    (F : AF C R.B) (t : PPTrial V I X) (x age) :
    r.play d F t x age = (r.c / s.c) * s.play d F t x age := by
  refine (dense_cuts F).induction_on x
    (isClosed_eq (r.continuous_play d F t age)
      (continuous_const.mul (s.continuous_play d F t age))) ?_
  intro y
  rw [r.play_eq d F t y age age (fun a => (r.screen d).mark _ a) (fun _ _ => rfl),
    s.play_eq d F t y age age (fun a => (s.screen d).mark _ a) (fun _ _ => rfl)]
  exact h.see d _

def genericPlay (t : PPTrial V Empty X) (x : ∀ Y, V Y → Sb (R.gen (F Y))) : ℝ :=
  R.gen.rankPP.len (t.read (S := R.gen.rankPP.toRawPP.pull F) (fun i => x _ i) Empty.elim)

theorem generic_play_eq (t : PPTrial V Empty X) (y) :
    genericPlay F t (cuts F y) =
      R.gen.rankPP.len ((castTerm F t y id).eval Empty.elim) := by
  rw [castTerm, eval_replace,genericPlay,PPTerm.read]
  congr 2
  funext Y i; cases i with
  | inl j => exact (Mor.push_top (R.gen.map (y Y j).f)).symm
  | inr j => cases j

theorem continuous_genericPlay (t : PPTrial V Empty X) :
    Continuous (genericPlay F t) := by
  rw [continuous_iff_continuousAt]; intro x
  refine (continuous_rk.tendsto _).comp
    (tendsto_eval t (S := R.gen.rankPP.pull F)
      (l := 𝓝 x) (x := fun z {_} i => i.elim (z _) Empty.elim)
      (y := fun i => i.elim (x _) Empty.elim) ?_)
  rintro Y (i|i)
  · exact ((continuous_apply i).comp (continuous_apply Y)).tendsto _
  · cases i

variable (t : PPTrial V Empty X) (x : ∀ Y, V Y → Sb (R.gen (F Y)))

def error (y : ∀ Y, V Y → Sb (R.gen (F Y))) :=
  t.cost (fun i => i.elim (fun j => dist (x _ j) (y _ j)) Empty.elim)

theorem approx [R.IsDense] {δ : ℝ} (hd : 0 < δ) :
    ∃ y, error F t x (cuts F y) < δ ∧
      |genericPlay F t x - genericPlay F t (cuts F y)| < δ := by
  have h : Continuous (error F t x) := by
    apply PPTerm.continuous_cost
    rintro Y (i|i)
    · exact continuous_const.dist ((continuous_apply i).comp (continuous_apply Y))
    · cases i
  have e : error F t x x = 0 :=
    (t.cost_congr (w' := fun _ => 0) (by
      rintro _ (i|i)
      · exact dist_self _
      · cases i)).trans t.cost_zero
  exact (dense_cuts F).exists_mem_open
    ((isOpen_lt h continuous_const).inter
      (isOpen_lt (continuous_const.sub (continuous_genericPlay F t)).abs continuous_const))
    ⟨x,e.trans_lt hd, (show |genericPlay F t x - genericPlay F t x| < δ by simpa)⟩

theorem error_play [RankQuotients.{0}] [ChamberGrade] [EvalRank] [v.canSpec.Good]
    {d : ℝ} (hd : 0 < d) (y age) :
    |r.play d F t x age / (r.c*d) - r.play d F t y age / (r.c*d)| ≤ error F t x y := by
  have h := mul_pos r.pos hd
  rw [← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm]
  refine (r.e.abs_trialLen_sub_le ..).trans ?_
  rw [sub_self, abs_zero, zero_mul, zero_add, error,
    ← t.cost_post ((r.c*d) * ·) (mul_zero _) (mul_add _)]
  refine le_of_eq (t.cost_congr ?_)
  rintro _ (i|i)
  · dsimp
    rw [max_eq_left h.le,r.isometry_sub.dist_eq]
  · cases i

/-- To estimate generic convergence of unmarked trial lengths, it suffices
to estimate generic convergence of traces on just two fixed objects. -/
theorem reduce_long [RankQuotients.{0}] [ChamberGrade] [RangeAPI] [EvalRank]
    [R.IsDense] {δ : ℝ} (hδ : 0 < δ) :
    ∃ X Y : R.C, ∀ {S : Arith} [TraceKit S] {v : S.Place} [v.canSpec.Good]
      (r : Reader R v) {d}, 0 < d → ∀ age,
      |r.play d F t x age / (r.c*d) - genericPlay F t x| <
        |r.e.trace (r.i.c X) (r.c*d) / (r.c*d) - R.rk X| +
        |r.e.trace (r.i.c Y) (r.c*d) / (r.c*d) - R.rk Y| + δ := by
  obtain ⟨y,ey,gy⟩ := approx F t x (half_pos hδ)
  obtain ⟨a,b,e⟩ := RangeAPI.formula (castTerm F t y id)
  let Q (a : Arrow R.B) := (R.obj.map a.f).range.quot
  refine ⟨Q a, Q b, ?_⟩
  intro S _ v _ r d hd age
  have short := (r.error_play F t x hd (cuts F y) age).trans_lt ey
  let err (a : Arrow R.B) :=
    r.e.trace (r.i.c (Q a)) (r.c*d) / (r.c*d) - R.rk (Q a)
  have dif (a : Arrow R.B) :
      a.len (r.screen d).S / (r.c*d) - a.len R.gen.rankPP = - err a := by
    rw [r.arrow_len,max_eq_left (mul_pos r.pos hd).le,sub_div,mul_div_cancel_right₀ _
      (mul_pos r.pos hd).ne',a.gen_len]
    dsimp [err,Q]
    ring
  have step :
      r.play d F t (cuts F y) age / (r.c*d) - genericPlay F t (cuts F y) =
        (-err a) - (-err b) := by
    rw [generic_play_eq, r.play_eq d F t y age id Empty.elim (fun _ i => nomatch i),
      e,e,sub_div, sub_sub_sub_comm,
      ← dif, ← dif]
    rfl
  have k : |r.play d F t (cuts F y) age / (r.c*d) - genericPlay F t (cuts F y)| ≤
      |err a| + |err b| := by
    rw [step]
    simpa using abs_sub (-err a) (-err b)
  change _ < |err a| + |err b| + _
  rw [abs_sub_lt_iff] at short gy ⊢
  have l := (abs_sub_le_iff.mp k)
  constructor
  · linarith only [short.1,l.1,gy.2]
  · linarith only [short.2,l.2,gy.1]

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader
