module

public import OAI.NumberTheory.Langlands.EN.TailHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SectorState
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Heat certificates on a regular Horizon -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
open Arith EN Filter _root_.MeasureTheory

variable {K : LabelKit} {R : Arith} [HaveSys] {u v : R.Place}
  {F : Regs K.groupoid R} (D : Horizon u F) {A B : Lab K}

/-- suffix test at every evaluation in a requested set -/
structure SuffixTest (S : u.Eval → Prop) (r y : ℝ → State D.loc A)
    (x : State D.loc A) (h q k : ℝ) : Prop where
  reg_x : D.reg x
  reg_r (t) : D.reg (r t)
  reg_y (t) : D.reg (y t)
  eval (e) : S e → Suffix (D.eval e ∘ r) (D.eval e ∘ y) (D.eval e x) h q k

namespace SuffixTest

variable {D} {S : u.Eval → Prop} {r y : ℝ → State D.loc A}
  {x : State D.loc A} {h q k : ℝ}
  (t : D.SuffixTest S r y x h q k)
section
include t

theorem image {e} (he : S e) :
    Suffix ((D.image e).app ∘ D.eval e ∘ r) ((D.image e).app ∘ D.eval e ∘ y)
      (D.image e (D.eval e x)) h q k :=
  (t.eval e he).map (isometry_iff_dist_eq.mpr fun a b => by simp [Print.dist_eq])

private lemma mean {E Z : Type} [MeasurableSpace E] (m : Measure E) [IsProbabilityMeasure m]
    [MetricSpace Z] (p : E → u.Eval) (hp : ∀ e, S (p e)) (f : State D.loc A → Z)
    (avg : ∀ {a b}, D.reg a → D.reg b → LMS.Average m
      (dist (f a) (f b) ^ 2)
      (fun e => dist (D.eval (p e) a) (D.eval (p e) b) ^ 2)) :
    Suffix (f ∘ r) (f ∘ y) (f x) h q k where
  rate _ _ := (avg (t.reg_r _) (t.reg_r _)).eq (.const _)
    (Eventually.of_forall fun e => (t.eval _ (hp e)).rate ..)
  toOutput _ hs := (avg t.reg_x (t.reg_y _)).eq (.const _)
    (Eventually.of_forall fun e => (t.eval _ (hp e)).toOutput _ hs)
  along _ _ := (avg (t.reg_y _) (t.reg_y _)).eq (.const _)
    (Eventually.of_forall fun e => (t.eval _ (hp e)).along ..)
  cross _ _ := (avg (t.reg_y _) (t.reg_r _)).eq
    (((avg (t.reg_y _) (t.reg_r _)).add (.const _)).add (.const _))
    (Eventually.of_forall fun e => (t.eval _ (hp e)).cross ..)

variable (hD : D.Valid)
include hD

theorem sector [GroupingEval R] [SystemGrouping R]
    (g : v.SectorOf u) (hs : ∀ e : v.Eval, S (e.expand u)) :
    Suffix (D.part v ∘ r) (D.part v ∘ y) (D.part v x) h q k :=
  t.mean v.law _ hs _ (fun {a b} ha hb => by
    simpa [hD.layer ha,hD.layer hb] using hD.dist_sector g a b)

theorem rep (hs : ∀ e, S e) :
    Suffix (D.rep.app ∘ r) (D.rep.app ∘ y) (D.rep x) h q k :=
  t.mean u.law id hs _ (fun {a b} ha hb => by
    refine ⟨?_,?_⟩
    · exact ((hD.good.dist_continuous ha hb).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · simp [Print.dist_eq]
      exact hD.good.integral_dist_sq ha hb)

end

theorem snd (hD : D.Valid)
    {x : State D.loc (A.prod B)} {a : State D.loc A} {b : State D.loc B}
    (hx : D.reg x) (ha : D.reg a) (hb : D.reg b)
    (hd : ∀ e, S e →
      (D.fiber e).rate B = q ∧ lon (D.eval e b) = k ∧
        ∀ t ≥ h, dist (D.eval e x) (D.eval e a ⊗ₑ warm (D.eval e b) t) ^ 2 =
          t^2 * (D.fiber e).rate B) :
    D.SuffixTest S (fun t => 0 ⊗ₑ anchor D.loc B t) (fun t => a ⊗ₑ warm b t) x h q k where
  reg_x := hx
  reg_r _ := hD.good.reg_tens (hD.good.reg_zero _) (hD.good.reg_warm _ (hD.good.reg_zero _))
  reg_y _ := hD.good.reg_tens ha (hD.good.reg_warm _ hb)
  eval e he := by
    rcases hd e he with ⟨rfl,rfl,H⟩
    simp only [Function.comp_def,anchor,hD.good.eval_tens e (hD.good.reg_zero _)
      (hD.good.reg_warm _ (hD.good.reg_zero _)),
      hD.good.eval_tens e ha (hD.good.reg_warm _ hb),
      hD.good.eval_warm e _ hb,hD.good.eval_warm e _ (hD.good.reg_zero _),hD.good.eval_zero]
    exact suffix_snd _ _ _ H

end SuffixTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon

namespace OAI.NumberTheory.Langlands.EN.Suffix

lemma idle {X : Type*} [MetricSpace X] (o x : X) (h) :
    Suffix (fun _ => o) (fun _ => x) x h 0 0 := by constructor <;> simp

theorem product {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
    {r y : ℝ → S A} {r' y' : ℝ → S B} {x : S A} {x' : S B} {h q q' k k' : ℝ}
    (a : Suffix r y x h q k) (b : Suffix r' y' x' h q' k')
    (hx : S.Centered x) (hr : ∀ t, S.Centered (r t)) (hy : ∀ t, S.Centered (y t)) :
    Suffix (fun t => S.mul (r t) (r' t)) (fun t => S.mul (y t) (y' t))
      (S.mul x x') h (q + q') (k + k') := by
  constructor
  · intro s t
    rw [(hr s).dist_mul_sq_left (hr t), a.rate, b.rate,mul_add]
  · intro t ht
    rw [hx.dist_mul_sq_left (hy t), a.toOutput _ ht, b.toOutput _ ht,mul_add]
  · intro s t
    rw [(hy s).dist_mul_sq_left (hy t),a.along,b.along,mul_add]
  · intro s t
    rw [(hy s).dist_mul_sq_left (hr t),(hy 0).dist_mul_sq_left (hr 0),a.cross,b.cross]
    ring

end OAI.NumberTheory.Langlands.EN.Suffix
