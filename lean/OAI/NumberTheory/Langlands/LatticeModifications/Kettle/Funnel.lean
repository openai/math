module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print

/-!
A valid printed invoice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

open Ordnance Filter Canteen
variable {R : Roster} {S : Shape R} {A : Ordnance S} {F : FieldOver R.toGround}
  {I K : Type} [Fintype I] {b : I → Wall.Badge S R.home}

open Insertion

def Invoice.stamp {P : Layer S} {Y : Farm P} (J : Invoice Y K) : Y.Print K :=
  ⟨J.div none, J.tip⟩

private lemma good_of_scale {κ v : ℝ} (hv : 0 < v) {x : Tip ℝ}
    (h : (x.map (v * ·)).Good (v * κ)) : x.Good κ where
  shallow_le := (mul_le_mul_iff_right₀ hv).mp h.shallow_le
  deep_le := (mul_le_mul_iff_right₀ hv).mp h.deep_le
  shallow_high := (mul_le_mul_iff_right₀ hv).mp (by rw [mul_sub]; exact h.shallow_high)
  deep_high := (mul_le_mul_iff_right₀ hv).mp (by
    rw [mul_sub,mul_left_comm v 2]; exact h.deep_high)
  safety e := (mul_le_mul_iff_right₀ hv).mp (by
    rw [mul_sub]; exact h.safety ((mul_lt_mul_iff_right₀ hv).mpr e))

private lemma flat_of_scale {v : ℝ} (hv : 0 < v) {x : Tip ℝ}
    (h : (x.map (v * ·)).Flat) : x.Flat :=
  ⟨mul_left_cancel₀ hv.ne' h.1,mul_left_cancel₀ hv.ne' h.2⟩

lemma Sweet.of_scale {κ v : ℝ} (hv : 0 < v) {f : Snack K → ℝ}
    (h : Sweet (v * κ) (fun x => v * f x)) : Sweet κ f where
  good k := good_of_scale hv (h.good k)
  excl e e' := h.excl (fun h => e (flat_of_scale hv h)) (fun h => e' (flat_of_scale hv h))


namespace Pipe.Seal
variable {X : A.Rig} {p : Pipe b X K}
  {s : ∀ i, Stripe (b i) A.D} {g : I → Serving A.D S F K}
  {t : unitBall F.K} {κ c H : ℝ} {w : S.Panel → ℝ}
  (h : p.Seal s g t κ c H)
include h

lemma sweet (a : X.farm.param.Touch) : Sweet κ (fun x => a.eval ((p.bill w).div x)) :=
  Sweet.of_scale A.positive <| h.inheritClosed a _ (closed_sweet _)
    (sweet_zero (mul_nonneg A.positive.le h.nonneg)) (fun i _ _ => (h.serve i).sweet _ _)

lemma le_ceiling (a : X.farm.param.Touch) (k : K) (x : Kind) :
    A.depth * a.eval ((p.bill w).div (k,x)) ≤ H :=
  h.inheritClosed a {f | f (k,x) ≤ H} (isClosed_le (continuous_apply _) continuous_const)
    h.ceiling (fun i y d =>
      (((h.serve i).sweet y d).le k x).trans ((h.serve i).cap y d k))

lemma eff (x) : VDivR.Eff ((p.bill w).div x) := by
  classical
  suffices ∀ B : Finset I, VDivR.Eff (∑ i ∈ B, p.flow i x) from this _
  intro B
  induction B using Finset.induction_on with
  | empty => simpa using (VDivR.eff_zero (t := X.farm.param))
  | @insert i B hi ih => rw [Finset.sum_insert hi]; exact (h.pump i x).eff.add ih

theorem valid (hw : S.ValidWidth (w - c • S.principal)) :
    (p.bill w).stamp.Valid κ (X.farm.hrz w) ((H / A.depth) • VDivR.scalar _) := by
  have ht (k : K) (x : Kind) : X.farm.InTip ((p.bill w).div (k,x)) (X.farm.hrz w)
      ((H / A.depth) • VDivR.scalar _) :=
    ⟨fun a => a.eval_nonneg (h.eff _).effective, fun a => by
      rw [map_smul, a.eval_scalar, smul_eq_mul, mul_one, le_div_iff₀' A.positive]
      exact h.le_ceiling a k x, h.weak hw _ _⟩
  exact {
    backs := fun k => ⟨h.nonneg, fun a => (h.sweet (w := w) a).good k, ht k _,ht k _,ht k _⟩
    excl := fun {_ _ a} => (h.sweet (w := w) a).excl }


open _root_.CategoryTheory

omit h [Fintype I] in
private lemma center_app (a : X.farm.param.Touch) {Y : Space R.k}
    (f : X.M.space ⟶ Y) :
    ptMap f a.center = a.A.center (f.app a.x) :=
  ptMap_point _ _ _

omit h [Fintype I] in
lemma mem_arbor (a : X.farm.param.Touch) (i d)
    (hp : a.A.center (X.M.map.app a.x) = post X.r (b i) d) : a.center ∈ X.arbor (b i) := by
  change ptMap X.O.base (ptMap X.M.map a.center) ∈ (b i).shade X.O.level
  rw [center_app, hp, post, ← bpt_comp]
  have e : X.O.base.app (X.O.spIncl.app (X.r.lands (b i) d)) = (b i).low X.O.level := by
    let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
    exact X.r.base _ _
  rw [Lintel.here, Category.assoc, ofPoint_comp, e]
  exact GD.mem_hull_singleton _ _

lemma at_port (a : X.farm.param.Touch) (i d)
    (hp : a.A.center (X.M.map.app a.x) = post X.r (b i) d) (x) :
    ptMap X.M.map a.center = ((g i).axle x).port X.screen d := by
  rw [center_app, hp, Axle.port, (h.serve i).badge x]
  rfl

theorem audit
    (detect : ∀ d : VDivR X.farm.param, RealCoeff.Rational d →
      (∀ a : X.farm.param.Touch, 0 ≤ a.eval d) → VDivR.Eff d) :
    (p.bill w).Audit X.M.map X.r b s g where
  eff k := by
    refine detect _ ((h.eff (w := w) (k,Kind.apex)).rational.sub
      (h.eff (w := w) (k,Kind.shallow)).rational) (fun a => ?_)
    rw [Invoice.ticket, map_sub]
    exact sub_nonneg.mpr ((h.sweet (w := w) a).good k).shallow_le
  rational x := (h.eff x).rational
  covers a x ha := by
    have : ∃ i, a.center ∈ X.arbor (b i) := by
      by_contra! he
      exact ha (h.eval_zero a he x)
    obtain ⟨i,hi⟩ := this
    use i
    erw [← center_app, ptMap_comp]
    exact hi
  lit a x i d ha hp := by
    rw [h.eval_single a (mem_arbor a i d hp)] at ha
    have ht : d ∈ ((g i).axle x).sat := by
      by_contra hn
      exact ha ((h.pump i x).dry a.A a.x a.hx d (h.at_port a i d hp x) hn)
    rw [Axle.sat,(h.serve i).badge x,(h.serve i).window x] at ht
    exact h.mask i d ht
  read a _ i d hd hp z hz x hx := by
    rw [h.eval_single a (mem_arbor a i d hp)]
    exact (h.pump i x).wet a.A a.x a.hx d z (h.at_port a i d hp x)
      ((h.serve i).window x ▸ hd) hz hx

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Pipe.Seal
