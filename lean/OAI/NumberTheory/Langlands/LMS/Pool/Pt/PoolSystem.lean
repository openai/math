module

public import OAI.NumberTheory.Langlands.LMS.PoolComplete
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs

/-!
# System induced by a pool

All algebraic identities are checked samplewise. The interval axiom
uses closure of the pool under projection to supply a witness.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

noncomputable section

namespace Pool.Pt

section

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {P : Pool μ L} {A B : Row C} {x y : P.Pt A} {z : P.Pt B}
  {f g : (i : Ω) → L i A} {k : (i : Ω) → L i B}

lemma rank_zero (P : Pool μ L) (A) : rk (0 : P.Pt A) = 0 :=
  (matches_zero P A).avg_rk.eq (Average.const _) (.of_forall fun i => (L i).rk_zero A)

lemma rk_act (e : A.Iso B) (x : P.Pt A) : rk (act e x) = rk x :=
  (x.matches_rep.act e).avg_rk.eq x.matches_rep.avg_rk
    (.of_forall fun i => (L i).rk_act ..)

lemma mono_act (e : A.Iso B) : Monotone (act e : P.Pt A → P.Pt B) :=
  fun {x y} h =>
    ((x.matches_rep.act e).le (y.matches_rep.act e)).mpr
      ((le_def.mp h).mono fun i hi => (L i).act_mono e hi)

lemma rk_sum (h : A.Same B) (x : P.Pt A) (y : P.Pt B) :
    h.sum.dim * rk (sum h x y) = A.dim * rk x + B.dim * rk y :=
  ((x.matches_rep.sum y.matches_rep h).avg_rk.const_mul _).eq
    ((x.matches_rep.avg_rk.const_mul _).add (y.matches_rep.avg_rk.const_mul _))
    (.of_forall fun i => (L i).rk_sum ..)

lemma rk_mul (x : P.Pt A) (y : P.Pt B) :
    rk (mul x y) = rk x + rk y :=
  (x.matches_rep.mul y.matches_rep).avg_rk.eq
    (x.matches_rep.avg_rk.add y.matches_rep.avg_rk)
    (.of_forall fun i => (L i).rk_mul ..)

lemma shear (x y : P.Pt A) :
    2 * gap (act (.shear (.refl A) (aid _)) (sum .rfl x y)) (sum .rfl x y) = gap x y :=
  let h := x.matches_rep.sum y.matches_rep .rfl
  (((h.act _).avg_gap h).const_mul 2).eq (x.matches_rep.avg_gap y.matches_rep)
    (.of_forall fun i => (L i).gap_shear ..)

lemma interval (h : A.Same B)
    (hp : ∀ i x y, (L i).proj h ((L i).sum h x y) = x)
    {x x' : P.Pt A} {y : P.Pt B} {z} (h1 : sum h x y ≤ z) (h2 : z ≤ sum h x' y) :
    ∃ t, z = sum h t y := by
  use pack (P.proj h z.mem)
  apply z.matches_rep.eq_ae ((matches_pack (P.proj h z.mem)).sum y.matches_rep h)
  rw [(x.matches_rep.sum y.matches_rep h).le z.matches_rep] at h1
  rw [z.matches_rep.le (x'.matches_rep.sum y.matches_rep h)] at h2
  filter_upwards [h1, h2] with i hi hi'
  obtain ⟨t, ht⟩ := (L i).sum_interval h hi hi'
  rw [ht, hp]

end

universe u v

variable {C : Ac.{max u v}} [Tensor C] [Rows C]
  {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → LMS C} (P : Pool μ L)
  (hp : ∀ i {A B} (h : Row.Same A B) x y, (L i).proj h ((L i).sum h x y) = x)
  (hc : ∀ A, CAT0 (P.Pt A))

private def system : LMS C where
  Pt := P.Pt
  complete _ _ := inferInstance
  cat _ A := hc A
  mass _ := rfl
  rk_zero := rank_zero P
  act := act
  sum := sum
  mul := mul
  rk_act := rk_act
  act_mono := mono_act
  rk_sum := rk_sum
  rk_mul := rk_mul
  gap_shear := shear
  sum_interval h := interval h (fun i => hp i h)
  act_refl x := (x.matches_rep.act _).eq x.matches_rep fun i => (L i).act_refl ..
  act_trans e f x :=
    (x.matches_rep.act (e.trans f)).eq ((x.matches_rep.act e).act f)
      fun i => (L i).act_trans ..
  act_zero e :=
    ((matches_zero P _).act e).eq (matches_zero P _) fun i => (L i).act_zero ..
  act_sum e f h x y :=
    ((x.matches_rep.sum y.matches_rep h).act (e.sum f h)).eq
      ((x.matches_rep.act e).sum (y.matches_rep.act f) _) fun i => (L i).act_sum ..
  act_sumAssoc h k x y z :=
    (((x.matches_rep.sum y.matches_rep h).sum z.matches_rep _).act (.sumAssoc h k)).eq
      (x.matches_rep.sum (y.matches_rep.sum z.matches_rep k) _)
      fun i => (L i).act_sumAssoc ..
  act_sumComm h x y :=
    ((x.matches_rep.sum y.matches_rep h).act (.sumComm h)).eq
      (y.matches_rep.sum x.matches_rep _) fun i => (L i).act_sumComm ..
  sum_zero_zero h :=
    ((matches_zero P _).sum (matches_zero P _) h).eq
      (matches_zero P _) fun i => (L i).sum_zero_zero ..
  act_mul e f x y :=
    ((x.matches_rep.mul y.matches_rep).act (e.mul f)).eq
      ((x.matches_rep.act e).mul (y.matches_rep.act f)) fun i => (L i).act_mul ..
  act_mulAssoc x y z :=
    (((x.matches_rep.mul y.matches_rep).mul z.matches_rep).act (.mulAssoc ..)).eq
      (x.matches_rep.mul (y.matches_rep.mul z.matches_rep)) fun i => (L i).act_mulAssoc ..
  act_mulComm x y :=
    ((x.matches_rep.mul y.matches_rep).act (.mulComm ..)).eq
      (y.matches_rep.mul x.matches_rep) fun i => (L i).act_mulComm ..
  act_oneMul x :=
    (((matches_zero P _).mul x.matches_rep).act (.oneMul _)).eq
      x.matches_rep fun i => (L i).act_oneMul ..
  act_mulOne x :=
    ((x.matches_rep.mul (matches_zero P _)).act (.mulOne _)).eq
      x.matches_rep fun i => (L i).act_mulOne ..
  act_sumMul h x y z :=
    (((x.matches_rep.sum y.matches_rep h).mul z.matches_rep).act (.sumMul h _)).eq
      ((x.matches_rep.mul z.matches_rep).sum (y.matches_rep.mul z.matches_rep) _)
      fun i => (L i).act_sumMul ..
  act_mulSum h x y z :=
    ((x.matches_rep.mul (y.matches_rep.sum z.matches_rep h)).act (.mulSum _ h)).eq
      ((x.matches_rep.mul y.matches_rep).sum (x.matches_rep.mul z.matches_rep) _)
      fun i => (L i).act_mulSum ..
  mul_zero_zero A B :=
    ((matches_zero P A).mul (matches_zero P B)).eq
      (matches_zero P _) fun i => (L i).mul_zero_zero ..
  act_shift e x t :=
    ((x.matches_rep.shift t).act e).eq ((x.matches_rep.act e).shift t)
      fun i => (L i).act_shift ..
  sum_shift h x y t :=
    ((x.matches_rep.shift t).sum (y.matches_rep.shift t) h).eq
      ((x.matches_rep.sum y.matches_rep h).shift t) fun i => (L i).sum_shift ..
  sum_sup h x x' y y' :=
    ((x.matches_rep.sup x'.matches_rep).sum (y.matches_rep.sup y'.matches_rep) h).eq
      ((x.matches_rep.sum y.matches_rep h).sup (x'.matches_rep.sum y'.matches_rep h))
      fun i => (L i).sum_sup ..
  shift_mul x y t :=
    ((x.matches_rep.shift t).mul y.matches_rep).eq
      ((x.matches_rep.mul y.matches_rep).shift t) fun i => (L i).shift_mul ..
  mul_sup_left x x' y :=
    ((x.matches_rep.sup x'.matches_rep).mul y.matches_rep).eq
      ((x.matches_rep.mul y.matches_rep).sup (x'.matches_rep.mul y.matches_rep))
      fun i => (L i).mul_sup_left ..

include hp hc in
theorem realize :
    ∃ (S : LMS C) (d : Disintegration S μ L), ∀ ⦃A⦄ ⦃f : ∀ i, L i A⦄, P.has f → d.Represents f := by
  let d : Disintegration (system P hp hc) μ L := {
    rep := rep
    integrable_dist_sq x y := (avg_dist_sq x y).integrable
    integral_dist_sq x y := (avg_dist_sq x y).integral_eq
    rep_zero := matches_zero P
    rep_shift x := (matches_rep x).shift
    rep_act e x := (matches_rep x).act e
    rep_sum h x y := (matches_rep x).sum (matches_rep y) h
    rep_mul x y := (matches_rep x).mul (matches_rep y)
    rep_sup x y := (matches_rep x).sup (matches_rep y)
    rep_inf x y := (matches_rep x).inf (matches_rep y)
  }
  exact ⟨_, d, fun _ _ hf => ⟨pack hf, matches_pack hf⟩⟩

end Pool.Pt

end

end OAI.NumberTheory.Langlands.LMS
