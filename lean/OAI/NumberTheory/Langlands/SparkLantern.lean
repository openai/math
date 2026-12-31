module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Spark
public import OAI.NumberTheory.Langlands.BrightTrial
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Rack.Maximal
import OAI.NumberTheory.Langlands.TitsMap

public section

namespace OAI.NumberTheory.Langlands.EN.RackLantern
open ArithmeticShtukas.Hum

universe u v
variable {K : LabelKit} {G : Geo K}
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type v}
variable {r : RackLantern G S} {J : JensenTest Ω} {g : Rack.Gens S Ω}
variable {d : Ω → ℝ} {e : ℝ}

lemma spark {A B : Lab K}
    {x : Ω → State G B} {p : Ω → State G A} {y : Ω → State G (A.prod B)}
    (hp : r.Bright J g p) (hy : r.Bright J g y)
    (ξ : Tits (State G (A.prod B))) (rate : ℝ)
    (h : ∀ i, rate * d i - ξ.busemann 0 (y i) ∈ Set.Icc 0 (e^2*d i))
    (near : ∀ i, dist (ξ.ray (y i) (2*d i)) (p i ⊗ₑ x i) ≤ e*d i) :
    Spark J g d e (fun i => r.draw (x i)) := by
  let f := fun z => S.act (r.zip A B).symm (r.draw z)
  have hf : Isometry f := (S.isometry_act _).comp (isometry_iff_dist_eq.mpr r.dist_draw)
  have f₀ : f 0 = 0 := by simp [f,r.zero,S.act_zero]
  refine ⟨_, _, hp, titsMap f ξ, rate, fun i => f (y i), Rack.Mark.act hy _, fun i => ?_,
    fun i => ?_⟩
  · rw [← f₀, titsMap_busemann hf]
    exact h i
  · have eqn : f (p i ⊗ₑ x i) = S.mul (r.draw (p i)) (r.draw (x i)) := by
      simp only [f, r.tens, S.act_symm_act]
    dsimp only
    rw [titsMap_ray hf, ← eqn, hf.dist_eq]
    exact near i

end OAI.NumberTheory.Langlands.EN.RackLantern

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Real ArithmeticShtukas.Hum

/-- Combined deficit and compression allowance. -/
@[expose] noncomputable def sparkFee (ε w : ℝ) := 30 * √ε * √w

variable {ε w t : ℝ}
private lemma toll (hw : 0 ≤ w) (ht : 0 ≤ t) (he : 0 ≤ ε) (he' : ε ≤ 1) {f : ℝ}
    (hf : f ≤ ε*t*w + ε*t*w) :
    f ≤ (sparkFee ε w)^2*t ∧
    10*√(t*f) + (ε*t*√w + 5*ε*t*√w) ≤ sparkFee ε w * t := by
  constructor
  · apply hf.trans
    unfold sparkFee
    simp only [mul_pow, sq_sqrt he, sq_sqrt hw]
    nlinarith [show 0 ≤ ε*t*w by positivity]
  · have h : √(t*f) ≤ 2 * √ε * t * √w := by
      apply sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [mul_pow, sq_sqrt he, sq_sqrt hw]
      nlinarith [mul_le_mul_of_nonneg_left hf ht, show 0 ≤ ε*t^2*w by positivity]
    have l : ε ≤ √ε := by nlinarith [sq_sqrt he, sqrt_nonneg ε]
    unfold sparkFee
    nlinarith [mul_le_mul_of_nonneg_right l (show 0 ≤ t*√w by positivity),
      show 0 ≤ √ε*t*√w by positivity]


universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type v}
variable {G : Geo finiteKit}
variable {r : RackLantern G S} {J : JensenTest Ω} {g : Rack.Gens S Ω}

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {m : Msg ι B M}

lemma spark [Rack.MarkGeoAPI.{u,v}] [FiniteAPI] [ThermalAPI] [ActAPI]
    {H : ℝ} {d : Ω → ℝ} (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 < H)
    {K : Mark ι B D} {x : Ω → State G D.lab} (hx : r.Bright J g x)
    (ok : ∀ i, OK w m K (d i) (x i))
    (he : 0 < ε) (he' : ε ≤ 1)
    (cost_le : ∀ i, cost m K (d i) (x i) ≤ ε*d i*w)
    (z : Ω → State G M)
    (near : ∀ i, dist (compress m K (d i) (x i)) (z i) ≤ 5*ε*d i*√w) :
    Spark J g d (sparkFee ε w) (fun i => r.draw (z i)) := by
  have h := ok J.center
  have v := FiniteAPI.trials h.msg h.mark
  obtain ⟨δ,hδ,hv⟩ := v.uniform he
  obtain ⟨s,hs,hf⟩ := v.full hδ
  have hy := hx.trial hd hd' hH ok hs
  let A := s.stage.a.C
  let N := s.stage.b.noise
  let y i := s.input m K (d i) (x i)
  let p i := anchor G A.lab (2*d i) ⊗ₑ anchor G N.lab (-1*d i)
  have hp : r.Bright J g p :=
    (RackLantern.Bright.anchor_mul hd hd' hH.le _ 2).tens
      (RackLantern.Bright.anchor_mul hd hd' hH.le _ (-1))
  have := h.good.split
  have ha i : Activation (d i) (y i) :=
    ActAPI.activation A N
      ((FiniteAPI.stages ((ok i).good_trial s) hs.valid).ready hf)
  have hd₁ i : deficit (d i) (y i) ≤ ε*d i*w + ε*d i*w := by
    have hh : deficit (d i) (y i) - _ ≤ _ :=
      (le_abs_self _).trans (hv s hs h.good (ok i).caps).2.2
    linarith [cost_le i]
  have ht i := toll h.pos.le (hd' i).1 he.le he' (hd₁ i)
  refine RackLantern.spark hp hy (joint G A.lab N.lab M) (rate G N.lab) (fun i => ?_) (fun i => ?_)
  · rw [mul_comm (rate G N.lab)]
    exact ⟨(ha i).nonneg, (ht i).1⟩
  · refine (dist_triangle _ (result (d i) (y i) (2*d i)) _).trans
      (le_trans (add_le_add ((ha i).split (by linarith [(hd' i).1])) ?_) (ht i).2)
    unfold result p
    rw [show d i - 2 * d i = -1*d i by ring]
    refine (dist_tens_le ..).trans ?_
    rw [dist_self, zero_add]
    exact (dist_triangle _ _ _).trans (add_le_add (hv s hs h.good (ok i).caps).1 (near i))

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
