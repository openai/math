module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Turn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Bill

/-! Reader endpoint convergence from coherent lengths, for rational inputs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Watch Filter Topology
open scoped unitInterval

/-- One snapshot. -/
structure Shot (R S : Arith) where
  v : S.Place
  r : Reader R v
  d : ℝ
  pos : 0 < d

variable {R S : Arith} {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}

namespace Shot

variable (q : Shot R S)

def duration := q.r.c * q.d

lemma duration_pos : 0 < q.duration := mul_pos q.r.pos q.pos

def trace (a : ℝ) (Y : R.C) := q.r.e.trace (q.r.i.c Y) (q.duration * a)

/-- Normalized trial length. -/
def obs (F : AF C R.B) (t : PPTrial V J X) (y : Inputs F V) (μ : J → I) :=
  q.r.play q.d F t y (fun j => q.d * μ j) / q.duration

variable [RankQuotients.{0}] [ChamberGrade]

def window := roll q.r q.pos.le

variable [TraceKit S]

lemma obs_eq [EvalRank] [q.v.canSpec.Good] (F : AF C R.B) (t : PPTrial V J X)
    {y : Inputs F V} (hy : Rational F y) (μ) :
    q.obs F t y μ =
      q.window.S.len (q.window.run (bill F t hy) μ) / q.duration := by
  have e : Reader.cuts F (witness F hy) = y := funext fun _ => funext (witness_cut F hy _)
  have k := q.r.play_eq q.d F t (witness F hy) (fun j => q.d * μ j) id
    (fun j => q.window.mark (μ j) _) (fun _ _ => rfl)
  rw [e] at k
  exact congrArg (· / q.duration) k

lemma arrow {a : ℝ} (ha : 0 ≤ a) (w : Arrow R.B) :
    w.len (q.r.sys (q.d * a)) / q.duration =
      a * R.rank (R.gen w.Y) - q.trace a (R.obj.map w.f).range.quot / q.duration := by
  change w.len (q.r.screen _).S / _ = _
  rw [q.r.arrow_len, ← mul_assoc, ← duration, max_eq_left (mul_nonneg q.duration_pos.le ha),
    sub_div, trace]
  congr 1
  rw [div_eq_iff q.duration_pos.ne']
  ring

end Shot

variable {ι : Type*}

/-- Normalized coherent lengths tend to the point value; also on fixed
multiples of the duration (then scaled accordingly). -/
def Aim (l : Filter ι) (q : ι → Shot R S) (x : Point R) : Prop :=
  ∀ a, 0 ≤ a → ∀ Y,
    Rate l (fun i => (q i).duration) (fun i => (q i).trace a Y) (a * x Y)

variable [RankQuotients.{0}] [ChamberGrade] [TraceKit S]
variable {l : Filter ι} {q : ι → Shot R S} {P : PointFunctor R}

lemma Aim.arrow (h : Aim l q P.point) {a : ℝ} (ha : 0 ≤ a) (w : Arrow R.B) :
    Rate l (fun i => (q i).duration)
      (fun i => w.len ((q i).r.sys ((q i).d * a))) (a * w.len (box P)) := by
  rw [Rate, box_len, mul_sub]
  simp_rw [Shot.arrow _ ha]
  exact tendsto_const_nhds.sub (h a ha _)

lemma Aim.split (h : Aim l q P.point) :
    Split l (fun i => (q i).duration) (fun i => (q i).window) (box P) := by
  refine ⟨fun i => (q i).duration_pos.le, fun w => ?_, fun a w => ?_, fun a w => ?_⟩
  · simpa only [mul_one, Shot.window, roll] using h.arrow zero_le_one w
  · simp_rw [Shot.window, early]
    exact h.arrow (sub_nonneg.mpr a.2.2) w
  · simp_rw [Shot.window, late]
    exact h.arrow a.2.1 w

lemma Aim.limit [EvalRank] [RangeAPI] [∀ v : S.Place, v.canSpec.Good]
    (h : Aim l q P.point) (F : AF C R.B) (t : PPTrial V J X) (y : Inputs F V) (hy : Rational F y)
    (μ : J → I) (s : Stops) (fit : s.Fits μ) :
    Tendsto (fun i => (q i).obs F t y μ) l (𝓝 (s.total μ (pointPrice F t P y))) := by
  rw [funext (pointPrice_rational F t hy P)]
  simp_rw [Shot.obs_eq _ F t hy]
  exact h.split.length _ _ _ fit

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
