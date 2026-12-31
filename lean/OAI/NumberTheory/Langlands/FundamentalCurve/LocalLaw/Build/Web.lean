module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tie
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.Chord

/-!
# Branch window interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

open UL

structure Web (F : Family D) (z : Vec I) where
  N : Type
  u : Ultrafilter N
  L : N → Type
  [lattice : ∀ n, Lattice (L n)]
  [ranked : ∀ n, Ranked (L n)]
  [window : ∀ n, Window (L n)]
  A : ∀ n, Label D I → Clip (L n)
  line : Tie F z → ℝ → ∀ n, L n

attribute [instance] Web.lattice Web.ranked Web.window

namespace Web

variable (W : Web F z)

abbrev here (t : Tie F z) (r) := base W.u (W.line t r)

abbrev act (t : Tie F z) (r) (p : Label D I) := clip W.u (W.line t r) (fun n => W.A n p)

def pay (t : Tie F z) (r p c) := (W.act t r p).pay (W.here t r) c

def fee (t : Tie F z) (r p c) := (W.act t r p).fee (W.here t r) c

structure Good : Prop where
  stationary (n p) : (W.A n p).Stationary
  valid (t) {r} (h : 0 < r) : Valid (W.here t r) (W.act t r)
  listing (t : Tie F z) (v : Vec I) (e : Agree v z t.x) (h : v t.x ≤ 1) :
    Listing F v (W.here t (v t.x)) (W.act t (v t.x))
  swap (t : Tie F z) {r} (h : 1 ≤ r) : W.line t.swap r = W.line t r
  chord (t) (p : Fraction) {a b c} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : c = (1-p.val)*a + p.val*b) :
    Chord W.u p (W.line t a) (W.line t c) (W.line t b)
  shift (t : Tie F z) {r} (h : 1 ≤ r) {c} (hc : 0 ≤ c) :
    W.pay t r (t.slip c) (r*c) = 0
  flat (t) {r} (h : 0 < r) (p c) {a} (ha : 0 < a) :
    W.pay t r (dose a p) (a*c) = a*W.pay t r p c

end Web
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
