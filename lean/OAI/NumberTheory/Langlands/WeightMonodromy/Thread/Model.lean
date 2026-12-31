module

public import OAI.NumberTheory.Langlands.ThreadOps
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Metric realization of thermal raws

`Model` has expansion for `Q`, giving mean and quadratic distance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology MeasureTheory

variable {K : Type} [Field K]

structure Model (T : Thermal K) where
  sys : LMS Wires
  pt {A} : T.Raw A → sys A
  generates : sys.Generates (fun {A} x => ∃ z : T.Raw A, z.Good ∧ pt z = x)
  pure : T.Single → sys.Pure
  pt_zero {A} : pt (0 : T.Raw A) = 0
  pt_shift {A} {x : T.Raw A} (hx : x.Good) (c : ℝ) :
    pt (x.shift c) = shift (pt x) c
  pt_act {A B} {x : T.Raw A} (hx : x.Good) (e : A.Iso B) :
    pt (x.act e) = sys.act e (pt x)
  pt_sum {A B} {x : T.Raw A} {y : T.Raw B} (hx : x.Good) (hy : y.Good) (h : A.Same B) :
    pt (x.sum h y) = sys.sum h (pt x) (pt y)
  pt_mul {A B} {x : T.Raw A} {y : T.Raw B} (hx : x.Good) (hy : y.Good) :
    pt (x.mul y) = sys.mul (pt x) (pt y)
  expansion {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good) :
    Tendsto (fun J => J ^ 2 * (T.Q x y J - 1 - (rk (pt x) - rk (pt y)) / J))
      atTop (𝓝 (dist (pt x) (pt y) ^ 2 / 2))
  upper {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 2 ≤ J) :
    J ^ 2 * (T.Q x y J - 1 - (rk (pt x) - rk (pt y)) / J) ≤
      100 * (1 + T.Q x y 1 + T.Q y x 1)
  lower {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 0 < J) :
    Real.exp ((rk (pt x) - rk (pt y)) / J) ≤ T.Q x y J

attribute [simp] Model.pt_zero

structure RawLaw (T : Thermal K) : Prop where
  measurable_price {A} (x y : T.Raw A) (J : ℝ) (i : Index) :
    Measurable (T.price x y J i)
  price_mul {A B} (x x' : T.Raw A) (y y' : T.Raw B) J i w :
    T.price (x.mul y) (x'.mul y') J i w = T.price x x' J i w + T.price y y' J i w
  price_act {A B} (e : Row.Iso A B) (x y : T.Raw A) :
    ∀ᶠ i in omega.f, ∀ J w, T.price (x.act e) (y.act e) J i w = T.price x y J i w
  good_zero {A} : (0 : T.Raw A).Good
  good_shift {A} {x : T.Raw A} (hx : x.Good) (c : ℝ) : (x.shift c).Good
  good_act {A B} {x : T.Raw A} (hx : x.Good) (e : A.Iso B) : (x.act e).Good
  good_sum {A B} {x : T.Raw A} {y : T.Raw B} (hx : x.Good) (hy : y.Good) (h : A.Same B) :
    (x.sum h y).Good
  good_mul {A B} {x : T.Raw A} {y : T.Raw B} (hx : x.Good) (hy : y.Good) :
    (x.mul y).Good
  price_bounded {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 0 < J) :
    ∃ C : ℝ, ∀ᶠ i in omega.f, ∀ w, T.price x y J i w ∈ Set.Icc (↑(-C) : EReal) C
  tendsto_Q {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun i => ∫ w, Real.exp ((T.price x y J i w).toReal / J) ∂(T.μ i))
      omega.f (𝓝 (T.Q x y J))

class ThreadAPI : Prop where
  rawLaw : ∀ {K} [Field K] (T : Thermal K), RawLaw T
  model : ∀ {K} [Field K] (T : Thermal K), Nonempty (Model T)

alias Thermal.rawLaw := ThreadAPI.rawLaw

namespace Thermal.Raw

variable [ThreadAPI] {T : Thermal K} {A B : Row Wires}

lemma good_zero : (0 : T.Raw A).Good := T.rawLaw.good_zero

namespace Good

variable {x : T.Raw A} {y : T.Raw B}

lemma shift (hx : x.Good) (c : ℝ) : (x.shift c).Good := T.rawLaw.good_shift hx c

lemma act (hx : x.Good) (e : A.Iso B) : (x.act e).Good := T.rawLaw.good_act hx e

lemma sum (hx : x.Good) (hy : y.Good) (h : A.Same B) : (x.sum h y).Good :=
  T.rawLaw.good_sum hx hy h

lemma mul (hx : x.Good) (hy : y.Good) : (x.mul y).Good := T.rawLaw.good_mul hx hy

end Good
end Thermal.Raw
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
