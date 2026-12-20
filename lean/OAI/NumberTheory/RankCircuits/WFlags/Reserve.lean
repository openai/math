/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Cap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G s r : Scale}

/-- Remove a positive adjustable residue error. `layer` inequalities on
affordable cuts can often be globalized by allowing such a multiplier. -/
lemma spend (hs : s ≤ r) (hr : r ≤ G) {x y : G.R} (b : G.R) (m : r.Mod b)
    (h : ∀ c : G.R, 0 < c → 1 ≼ₐ[G.res r.v] c → x ≤ₐ[G.res s.v] y + c*b) :
    x ≤ₐ[G.res s.v] y := by
  by_contra k
  have pos : 0 < x-y := by trop
  let c := (x-y)/(2*(1+|b|))
  have l : 1 ≼ₐ[G.res r.v] (x-y) := by rtrop
  have u : b ≼ₐ[G.res r.v] 1 := by rtrop
  have e := h c (by unfold c; trop) (by unfold c; trop)
  have a : c*b ≤ (x-y)/2 := by
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by trop)]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) pos.le]
  trop only [k,e,a]

lemma spend_abs (hs : s ≤ r) (hr : r ≤ G) {x y : G.R} (b : G.R) (m : r.Mod b)
    (h : ∀ c : G.R, 0 < c → 1 ≼ₐ[G.res r.v] c →
      x ≤ₐ[G.res s.v] y + c*b ∧ y ≤ₐ[G.res s.v] x + c*b) :
    x =ₐ[G.res s.v] y :=
  AlmostLE.antisymm (spend hs hr b m fun c hc hl => (h c hc hl).1)
    (spend hs hr b m fun c hc hl => (h c hc hl).2)

namespace Square.Curve.Bundle

variable {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

/-- Slack from `a.cap` inside the score interval. -/
@[layer_integral] def reserve (F : X.Flag) (l u : ℝˢ)
    (ml : G.Mod l := by score_mod) (mu : G.Mod u := by score_mod) : G.R :=
  lineInt l u (fun x => a.cap - a.d (F.cut x))

variable [C.Compact] {F : X.Flag} {l u : ℝˢ}
open scoped HX.Sizes

lemma reserve_eq (h : F.Within l u) (e : l ≤ u)
    (ml : G.Mod l := by score_mod) (mu : G.Mod u := by score_mod) :
    a.reserve F l u =
      (G.res u-G.res l)*a.cap - (a.dg F - G.res l * a.vol) := by
  have : Legal X' := a.legal_hot
  rw [a.dg_window h e, ←lineInt_const (ma := ml) (mb := mu) e]
  layer x; split <;> simp

lemma mod_reserve [W.Graded] (h : F.Within l u) (e : l ≤ u)
    (cost : t.r.Mod (a.dg F))
    (ml : t.r.Mod l) (mu : t.r.Mod u) :
    t.r.Mod (a.reserve F l u) := by
  rw [a.reserve_eq h e]; rtrop

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
