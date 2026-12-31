module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Decode

/-!
# Passing a field identification through deletion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l : Type} [Field k] [Field l] {D : Clock k} {e : Retag k l}
variable {C : Pseudo l Timed} [∀ i, IsPrest (C.obj i)]
variable {r : Link e D (complete C)} (R : Reception r)
variable {T S S' : Type} {I J : Cof} {P : Port D I T}
variable {Q : Sheet (stage C I).floor S} {Q' : Sheet (stage C J).floor S'}

namespace Reception

/-- The stage comparison on linearized bundles and sheets. -/
abbrev tv (I) := (R.seat I).leg.below

/-- Cover identification on J, given the one at I.
`b` is the cover identification in the model across deletion. -/
def socket (d : Earlier J I)
    (b : Knot Q' (Q.view (dropTo C d).below))
    (u : Knot (Q.view (R.tv I)) P) :
    Knot (Q'.view (R.tv J)) (shift d P) :=
  (b.view (R.tv J)).trans
    (((R.via d).symm.knot Q).trans
      (u.view (D.step d).below))
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable {V : SheetBundle Q i} {V' : SheetBundle Q' i} {B : SheetBundle P j}

/-- Hence bundle correspondence too. -/
theorem socket_bundle (d : Earlier J I)
    {b : Knot Q' (Q.view (dropTo C d).below)}
    {u : Knot (Q.view (R.tv I)) P}
    (t : Aligned b V' (transport (dropTo C d).below V))
    (h : Aligned u (transport (R.tv I) V) B) :
    Aligned (R.socket d b u) (transport (R.tv J) V')
      (transport (D.step d).below B) :=
  (t.view (R.tv J)).trans
    (((R.via d).symm.aligned V).trans
      (h.view (D.step d).below))

end Reception


open Forms Monitor
variable [Points k] [Points l]

/-- Change of complete receiver. For the scalar choices in the recipe this will
follow by change-of-base-field transport for matching elliptic curves. -/
def PickUp (e : Retag k l) : Prop :=
  ∀ {X : Clock k} {Y : Clock l} (q : Link e X Y), q.Dense →
    ∀ (M : Markings Y.site), (M.native True).Exact →
    ∀ {i} [Fintype i] [DecidableEq i] (V : FrameLaw Y.floor i),
    ∀ {c a},
    Sample Y.deck (M.native True) V c a →
    Sample X.deck (Markings.native (fun n => (M n).view q.top) True)
      (V.view q.below) c a

variable [HaveOmega k] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Model measurement computes the intrinsic recipe. -/
theorem Reception.wired (h : R.Heard I) (pick : PickUp e)
    (m : ((rightMarks C I I.enumerate).native True).Exact)
    {i j} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    {V : SheetBundle Q i} {B : SheetBundle P j}
    {u : Knot (Q.view (R.tv I)) P}
    (g : Aligned u (transport (R.tv I) V) B) {c a}
    (s : Sample (stage C I).deck ((rightMarks C I I.enumerate).native True) V.flat c a) :
    listen B c a := by
  have t := pick (R.seat I).leg (h I Set.Subset.rfl).1 _ m _ s
  simp_rw [(h I Set.Subset.rfl).2] at t
  exact read_aligned g t

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
