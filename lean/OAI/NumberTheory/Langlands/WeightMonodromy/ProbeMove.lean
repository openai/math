module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.NumberTheory.Langlands.ScalarMove
import OAI.NumberTheory.Langlands.WeightMonodromy.Bars

/-!
Assembling analytic probe motion from cyclic letter moves.
-/

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Analysis.Langlands

open EN WChip MeasureTheory

variable [Env] [HeatGrade] {G : Geo finiteKit} [Control G] [Split G]
  {p : ℕ} [Fact p.Prime] {s : ℝ}
  {I : Type} {H : Submodule ℝ (I → ℝ)} (r : Spin H) (j : JAction G H)
  {T : Type} [Finite T] [AddCommGroup T] [PPow p T]

local notation "S" => G.socket

lemma act_move (C : WChip G p .base s) (z : I → AinfC p)
    (hz : ∀ l, r.Moving S j (fun i => C.act (Z p l) (z i))) :
    r.Moving S j (fun i => C.act T (z i)) := by
  let b := bars p T
  have e (x) : C.act T x = ∑ a, (S).castMap (b.incl a) ≫ₐ
      C.act (b.part a) x ≫ₐ (S).castMap (b.proj a) := by
    calc
      _ = (∑ a, (S).castMap (b.incl a) ≫ₐ (S).castMap (b.proj a)) ≫ₐ C.act T x := by
        rw [b.total_castMap,Mor.aid_seq]
      _ = _ := by
        rw [Mor.sum_seq]
        exact Finset.sum_congr rfl fun a _ => by rw [Mor.seq_assoc, C.act_natural]
  conv => arg 4; ext i; rw [e]
  exact Spin.moving_sum fun a => (r.fixed S j _).seq ((hz _).seq (r.fixed S j _))

omit [HeatGrade] in
open Classical in
public lemma paint_sum (C : WChip G p .base s) {κ : Type} [Fintype κ]
    (σ : SimpleFunc Square.Xi κ) (x : κ → AinfC p) :
    C.paint σ T x = ∑ a, C.paint σ T (fun b => if a = b then 1 else 0) * C.act T (x a) := by
  let δ (a b : κ) := if a = b then (1 : AinfC p) else 0
  have he : ∑ a, δ a * (fun _ => x a) = x := by
    funext b; simp [δ,ite_mul]
  simpa only [map_sum,map_mul,paint_const] using congrArg (C.paint σ T) he.symm

lemma paint_move (C : WChip G p .base s) {κ : Type} [Fintype κ]
    (σ : SimpleFunc Square.Xi κ) (z : I → κ → AinfC p)
    (hz : ∀ a l, r.Moving S j (fun i => C.act (Z p l) (z i a))) :
    r.Moving S j (fun i => C.paint σ T (z i)) := by
  classical
  conv => arg 4; ext i; rw [paint_sum]
  refine Spin.moving_sum fun a => ?_
  simp only [Mor.mul_def]
  exact (act_move r j C _ (hz a)).seq (r.fixed S j _)

namespace Sight

open ArithmeticGeometry.Langlands

public lemma Probe.ray_good {Ω : Type} [Finite Ω] [Nonempty Ω]
    {d : Adic.Drift p} (k : Probe Ω d)
    (C : WChip G p .base k.level) (x : I → d.T.X)
    (good : ∀ a b l, r.Moving S j (fun i => C.act (Z p l) (k.coeff (x i) a b))) :
    j.good (fun i => k.ray C (x i) (r.h i)) := by
  have ha : r.Moving S j (fun i => k.arrow C (x i)) :=
    Spin.moving_sum (fun a => (paint_move r j C _ _ (good a)).seq (r.fixed S j _))
  apply j.push k.gate.symm
  exact (r.view_iff S j (((S).wireFor k.T).prod ((S).wireFor k.S)) (fun i =>
    ((S).W.dual (r.h i)).graphSb (((S).W.eval _).map (k.arrow C (x i))))).mp ha

end Sight
end OAI.NumberTheory.Langlands.WeightMonodromy
