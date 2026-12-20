module

public import OAI.NumberTheory.RankCircuits.Aero.Truss

/-! # Leg rides -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Nominally constant-speed record leg. -/
structure Car (S : Scene) where
  site : ℝ → S.Site
  rate : ℝ
  step (x y) : Scene.Step (site x) (site y) |rate * (x-y)|

lemma car_exists {p q r : S.Site} {t} (h : Scene.Mix t p q r) :
    ∃ c : Car S, c.site 0 = p ∧ c.site 1 = q ∧ c.site t = r := by
  cases h with | apt a p q =>
  refine ⟨⟨fun x => a.site ((1-x) • p + x • q), dist p q, ?_⟩, by simp,by simp,rfl⟩
  intro x y
  convert Scene.Step.apt a _ _ using 1
  rw [abs_mul,abs_of_nonneg dist_nonneg,@dist_comm _ _ p q]
  simp only [dist_eq_norm]
  rw [show (1-x) • p + x • q - ((1-y) • p + y • q) = (x-y) • (q-p) by module,
    norm_smul,Real.norm_eq_abs,mul_comm]


namespace Truss

structure Train (T : Truss K α) (S : Scene) where
  car : T.R → Car S
  plus : T.I → ℝ
  minus : T.I → ℝ
  v : T.I → ℝ
  w : T.I → ℝ

variable {T : Truss K α}

namespace Train
variable (c : T.Train S)

def plusAt (t : ℝ) (i) := c.plus i + c.v i * t

def minusAt (t : ℝ) (i) := c.minus i - c.w i * t

def speed : T.Leg → ℝ := Sum.elim (fun r => (c.car r).rate) (Sum.elim c.v c.w)


def park (t : T.Leg → ℝ) : T.Pos S where
  point r := (c.car r).site (t (.inl r))
  plus i := c.plusAt (t (.inr (.inl i))) i
  minus i := c.minusAt (t (.inr (.inr i))) i

def ride (t : ℝ) : T.Pos S := c.park (fun _ => t)

def site (d : T.Leg) (t : ℝ) := seat (c.ride t) d

lemma seat_park (t) :
    seat (c.park t) = fun d => c.site d (t d) := by funext d; rcases d with _|_|_ <;> rfl


lemma lift {t} {p q r : T.Pos S} (h : Lerp t p q r) :
    ∃ c : T.Train S, c.ride 0 = p ∧ c.ride 1 = q ∧ c.ride t = r := by
  choose car h₀ h₁ ht using fun d => car_exists (h.point d)
  let c : T.Train S := ⟨car,p.plus,p.minus,fun i => q.plus i - p.plus i,
    fun i => p.minus i - q.minus i⟩
  refine ⟨c, Pos.ext (funext h₀) ?_ ?_,Pos.ext (funext h₁) ?_ ?_,Pos.ext (funext ht) ?_ ?_⟩
  all_goals funext i; simp [ride,park,c,plusAt,minusAt,h.plus,h.minus]; try ring


lemma interior_ride (hx : Interior (showAt (c.ride 0))) (hy : Interior (showAt (c.ride 1)))
    {t} (ht : t ∈ Set.Icc 0 1) : Interior (showAt (c.ride t)) := by
  simp only [Interior,sep_iff,strict_iff,ride,park,plusAt,minusAt] at *
  refine ⟨hx.1,fun i => ?_⟩
  rcases ht.1.eq_or_lt with e|e
  · rw [← e]; exact hx.2 i
  have := sub_nonneg.mpr ht.2
  linear_combination (1-t) * (hx.2 i) + t * (hy.2 i)


/-- Local setting for interpolation. -/
structure Track (U : Set ℝ) : Prop where
  convex : Convex ℝ U
  valid {t} (h : ∀ d, t d ∈ U) : (showAt (c.park t)).Valid

lemma track_nhds {t} (ht : Interior (showAt (c.ride t))) :
    ∃ U, IsOpen U ∧ t ∈ U ∧ c.Track U := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ∀ i, c.minusAt z.1 i ≤ c.plusAt z.2 i := by
    rw [eventually_all]
    intro i
    exact (Filter.Tendsto.eventually_lt
      (show ContinuousAt (fun z : ℝ × ℝ => c.minusAt z.1 i) (t,t) by unfold minusAt; fun_prop)
      (show ContinuousAt (fun z : ℝ × ℝ => c.plusAt z.2 i) (t,t) by unfold plusAt; fun_prop)
      ((strict_iff _).mp ht.2 i)).mono (fun _ hz => hz.le)

  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,convex_ball _ _,?_⟩
  intro u hu
  refine ⟨(sep_iff _).mpr ((sep_iff _).mp ht.1),(good_iff _).mpr (fun i => ?_)⟩
  exact sub (show (u (.inr (.inr i)),u (.inr (.inl i))) ∈ Metric.ball (t,t) r by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (hu _) (hu _)) i


lemma faster (d : T.I ⊕ T.I) (x y : ℝ) :
    ∃ u v, c.site (.inr d) x = S.core u ∧ c.site (.inr d) y = S.core v ∧
      dist u v = |c.speed (.inr d) * (x-y)| := by
  cases d
  · refine ⟨_,_,rfl,rfl,?_⟩
    simp [ride,park,speed,plusAt,Real.dist_eq,mul_sub]
  · refine ⟨_,_,rfl,rfl,?_⟩
    rw [dist_comm]
    simp [ride,park,speed,minusAt,Real.dist_eq,mul_sub]

    congr 1; ring
