module

public import OAI.NumberTheory.Langlands.ScreenBasic
public import OAI.NumberTheory.Langlands.Poles
public import OAI.NumberTheory.Langlands.BTSmoothing
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.PassiveSmooth

/-!
# Page lines on a screen

For a solid screen, reading a page piece in either direction is
isometric with Gaussian displacement law. Thus any opposite
isometric direction (e.g. from an emitter) will itself have
Gaussian law. See `Normal.dual` for this reflection principle.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Flip time in negative directions. -/
def Polarity.time : Polarity → ℝ → ℝ
  | .pos, t => t
  | .neg, t => -t

lemma Polarity.abs_sub_time (a : Polarity) (t u : ℝ) :
    |a.time t - a.time u| = |t - u| := by
  cases a with
  | pos => rfl
  | neg =>
    change |-t - -u| = _
    rw [show -t - -u = -(t - u) by ring, abs_neg]

namespace EN.Screen

open Lab ProbabilityTheory
variable {K : LabelKit} {G : Geo K} {A B : Lab K} {X : BTProb}
variable (s : Screen G A X)

/-- Page ray on a screen. -/
def line (a : Polarity) (p : Piece A B) (t : ℝ) : X := s.view (readLine G p (a.time t))

/-- The corresponding smoothed page flag. -/
def lineFlag (a : Polarity) (p : Piece A B) (w : PosReal) : Score2 (BTWin (0 : X) w) :=
  rayFlag 0 w (s.line a p)

lemma line_start (a : Polarity) (p : Piece A B) : s.line a p 0 = 0 := by
  rw [line, show a.time 0 = 0 from by cases a; exact rfl; exact neg_zero, readLine_zero, s.zero]

variable {s}

lemma Solid.dist_line (hs : s.Solid) (a : Polarity) (p : Piece A B) (t u : ℝ) :
    dist (s.line a p t) (s.line a p u) = |t - u| * √(rate G B) := by
  rw [line, line, (hs.normal ..).tight.dist_eq (hs.normal ..).tight,
    dist_readLine, a.abs_sub_time]

lemma Solid.isBTRay (hs : s.Solid) (a : Polarity) (p : Piece A B) :
    IsBTRay 0 (s.line a p) where
  start := s.line_start ..
  dist _ _ := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, ← s.line_start a p, hs.dist_line, hs.dist_line]
    simp

end EN.Screen

open MeasureTheory

lemma BT.mirror_displacement {X : Type*}
    [Lattice X] [Ranked X] [BT X] [BT.Flat X] [MetricSpace X] [BTMetric X]
    (x y : X) :
    displacement (interp x y (1/2)) x =
      (displacement (interp x y (1/2)) y).map (fun t => -t) := by
  have h₁ : (0:ℝ) ≤ 1/2 := by norm_num
  have h₂ : (1/2:ℝ) ≤ 1 := by norm_num
  have l := BT.displacement_apt x y ((0 : Ramp).mix .id (1/2)) 0
  have r := BT.displacement_apt x y ((0 : Ramp).mix .id (1/2)) .id
  rw [BT.apt_zero] at l
  rw [BT.apt_id] at r
  rw [BT.interp_eq_apt, l, r]
  simp only [Ramp.mix_apply _ _ h₁ h₂, Ramp.zero_apply, Ramp.id_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  simp only [Function.comp_apply]
  ring

lemma SplitData.Valid.dual_norm {R Y : Type*} [NonUnitalRing R] [MetricSpace Y] [Zero Y]
    {d : SplitData R Y} (hd : d.Valid)
    {f g} (h : f * g * f = f) (k : g * f * g = g) :
    dist (d.pt .pos f) 0 = dist (d.pt .neg g) 0 := by
  have q := hd.dual_pair h k
  rw [← hd.norm .pos ⟨_, h⟩, ← hd.norm .neg ⟨_, k⟩, pairing,
    hd.dual_dist h k, dist_comm 0] at q
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith

namespace EN.Screen

open ProbabilityTheory

variable {K : LabelKit} {G : Geo K} {A : Lab K} {X : BTProb} {s : Screen G A X}
variable [BT.Flat X]

/-- Gaussian law reflected through the origin. -/
lemma Normal.reflect {x y : State G A} (hy : s.Normal y)
    (hx : s.Tight x) (he : dist x 0 = dist y 0)
    (hd : dist x y = dist x 0 + dist 0 y) : s.Normal x := by
  have := BT.cat X
  have mid : 0 = interp (s.view x) (s.view y) (1/2) := by
    apply eq_interp (by norm_num) (by norm_num)
    · rw [hx.dist_eq hy.tight, dist_comm, hx, hd, he, dist_comm 0]
      linarith
    · rw [hx.dist_eq hy.tight, dist_comm, hy.tight, hd, he, dist_comm 0]
      linarith
  refine ⟨hx, ?_⟩
  rw [mid, BT.mirror_displacement, ← mid, hy.gaussian, gaussianReal_map_neg, neg_zero, he]

/-- Reflection criterion to deduce Gaussianity on a graph
from the negative pad ray. -/
lemma Normal.dual {R : Type*} [NonUnitalRing R]
    {d : SplitData R (State G A)} {f g}
    (hy : s.Normal (d.pt .neg g)) (hd : d.Valid)
    (hf : s.Tight (d.pt .pos f)) (h : f * g * f = f) (k : g * f * g = g) :
    s.Normal (d.pt .pos f) :=
  hy.reflect hf (hd.dual_norm h k) (hd.dual_dist h k)

lemma Normal.ray_dual {R : Type*} [NonUnitalRing R]
    {P : SplitRay R (State G A)} {f g} {t : ℝ}
    (hy : s.Normal (P.pt .neg g t)) (hP : P.Valid) (ht : 0 ≤ t)
    (hf : s.Tight (P.pt .pos f t)) (h : f * g * f = f) (k : g * f * g = g) :
    s.Normal (P.pt .pos f t) :=
  Normal.dual hy (hP.slice ht) hf h k

end EN.Screen
end OAI.NumberTheory.Langlands
