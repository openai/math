module
public import OAI.NumberTheory.RankCircuits.Dynamo.Inlay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


private theorem sugar :
    |cold (-(thinFraction*tick)) - 1 - zR*hR| ≤ (zR*hR)^2 ∧
    |cold (-(thinFraction*(-tick))) - 1 + zR*hR| ≤ (zR*hR)^2 := by
  rw [mul_neg,neg_neg]
  have e : ρ (thinFraction*tick) = zR*hR :=
    Scale.res_mul (by trop) (by trop)
  constructor
  · simpa only [Scale.res_neg,sub_eq_add_neg,
      e, neg_sq] using cold_taylor (s:= -(thinFraction*tick)) (by trop)
  · simpa only [e] using cold_taylor (s:=thinFraction*tick) (by trop)

/-- Weighted glaze. -/
def sweet (t : ℝˢ) (b : 𝕜) :=
  (1-leanR)*v.glaze t tick b + leanR * v.glaze t (-tick) b

private theorem side {a a' b c i : 𝕜} (n : 0 ≤ a)
    (price : a' - a ≺ hR*(1+a)) (cap : b ≼ 1+a)
    (size : i ≼ zR*hR) (tail : |c - 1 - i| ≤ (zR*hR)^2) :
    c * ((1-zR)*b + zR*a') - ((1+i)*((1-zR)*b + zR*a) + zR*(a'-a))
      ≺ zR*τ*(1+a) := by
  suffices
      (c-1-i) * ((1-zR)*b + zR*a') + i*zR*(a'-a) ≺ zR*τ*(1+a) by
    convert this using 1; ring
  trop

theorem Regular.sweet_est {v : Voice E V} (p : v.Regular)
    {t} (w : Midwatch t) {b} (cap : b ≼ 1+v.a t) :
    v.sweet t b - b - zR*(v.a t - b + τ*b) ≺ zR*τ*(1+v.a t) := by
  let x := v.a (t+tick) - v.a t
  let y := v.a (t-tick) - v.a t
  let mix := (1-zR)*b + zR*v.a t
  let r := zR*τ*(1+v.a t)
  let hot := (1+zR*hR)*mix + zR*x
  let cold' := (1 + -(zR*hR))*mix + zR*y
  have gp : v.glaze t tick b - hot ≺ r :=
    side (v.a_nn t) (p.prices w).1 cap (by trop) sugar.1
  have gm : v.glaze t (-tick) b - cold' ≺ r := by
    unfold glaze
    rw [← sub_eq_add_neg t]
    exact side (v.a_nn t) (p.prices w).2 cap (by trop) (by simpa only [sub_neg_eq_add] using sugar.2)


  have a : zR*leanR*(x+y) + zR*drift*x ≺ r := by
    unfold x y r; trop only [p.balance w,p.prices w,drift_tick]
  have d : zR*(drift*hR-τ)*mix + zR*τ*(zR*(v.a t-b)) ≺ r := by
    unfold mix r; trop only [cap,drift_tick]
  suffices
      (1-leanR)*(v.glaze t tick b-hot) + leanR*(v.glaze t (-tick) b - cold') +
      (zR*leanR*(x+y) + zR*drift*x) +
      (zR*(drift*hR-τ)*mix + zR*τ*(zR*(v.a t-b))) ≺ r by
    unfold r at this
    convert this using 1
    unfold sweet hot cold' drift mix
    ring
  trop only [a,d,gp,gm]
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
