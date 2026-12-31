module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadLights
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Chamber tangents

Link to arithmetic `tanDist` and criterion for exactness on subsystems.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable [RankQuotients.{0}]
variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
variable {R : Arith} {v : Place R}
variable (e : v.Eval) (s : Specialization v) {F : TFun C R.B}
variable (f : S.Emb (R.wireOver F))

theorem chamber_winDist (d) (x y : S.pred X) :
    dist ((chamber e s f d).sp x) ((chamber e s f d).sp y) / d =
      e.winDist s (F X) d (f x) (f y) := by
  erw [Place.Eval.winDist, Place.Eval.winGap, Place.Eval.winGap, ← add_div]
  congr 1
  rw [chamber_sp, chamber_sp]
  have g := (e.Q (-d) 0).gap_app (s.sp _ _ (F X) (f y)) (s.sp _ _ (F X) (f x))
  have h := (e.Q (-d) 0).gap_app (s.sp _ _ (F X) (f x)) (s.sp _ _ (F X) (f y))
  exact congrArg₂ _ h g

variable [TangentAPI] [s.Good]

theorem chamber_short (x y : S.pred X) :
    Tendsto (fun d => dist ((chamber e s f d).sp x) ((chamber e s f d).sp y) / d) (𝓝[>] 0)
      (𝓝 (e.tanDist s (F X) (f x) (f y))) :=
  (e.tendsto_tanDist ..).congr fun d => (chamber_winDist e s f d x y).symm

theorem chamber_dist_mono (x y : S.pred X) {a b : ℝ} (h : a ≤ b) :
    dist ((chamber e s f a).sp x) ((chamber e s f a).sp y) / a ≤
      dist ((chamber e s f b).sp x) ((chamber e s f b).sp y) / b := by
  rw [chamber_winDist, chamber_winDist]
  exact e.winDist_mono _ _ _ _ h

omit [TangentAPI] [s.Good] in
theorem chamber_lights {d : ℝ} (g : (chamber e s f d).Good d) {H : S.Sub}
    (h : ∀ {X} {x y : S.pred X}, H.mem x → H.mem y →
      e.tanDist s (F X) (f x) (f y) = dist x y) :
    (chamber e s f d).Lights H := by
  refine g.lights fun {_ x y} hx hy => le_antisymm (g.dist_sp x y) ?_
  rcases le_or_gt d 0 with h0|h0
  · rw [max_eq_right h0, zero_mul]
    exact dist_nonneg
  · rw [max_eq_left h0.le, ← le_div_iff₀' h0, chamber_winDist, ← h hx hy]
    exact e.tanDist_le_win _ _ h0 _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
