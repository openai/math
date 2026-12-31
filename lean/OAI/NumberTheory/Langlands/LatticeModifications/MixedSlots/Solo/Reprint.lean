module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Singleton
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Resolve

/-!
# Transfer mixed geometry onto the homogeneous arithmetic itself
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith Wall
open scoped Flume

structure Solo (v : Word l) where
  globe : l.Globe (Σ _ : Unit, ↥v.a.slots)

namespace Solo

variable {v : Word l} (s : Solo v)

abbrev score : Piece l :=
  { B := Unit
    key := fun _ => { Leg := S.Leg, aux := S.aux }
    word := fun _ => v
    globe := s.globe }

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R}
  (t : Lab.Trial (studio S f p) v)

abbrev trial : Trial s.score where
  I := t.I
  U := t.U
  run _ := t.r
  valid _ := t.valid
  W := t.s.W
  positive := t.allowed.positive
  grows := t.allowed.grows
  bank _ := t.b

abbrev costs (d : Stamp s.score) (X : d.Rig) :=
  renamePrice ((s.trial t).identify ()) ∘ d.costs X (s.trial t)

variable {d : Stamp s.score} {H : d.Header}
  (X : d.Rig) (hx : H.On X.cell)
  [Complete B.R] [Flume] {m : Threshold} (reg : Register s.score f m)
  (header : d.CanPrint H guild (s.score.floor m))
  (news : (studio S f p).Bulletin v)

local notation "model" => d.column H X hx d.book
local notation "price" => s.costs t d X

structure Story : Prop where
  degree : v.volume = ∑ i, (model).mass 0 i
  bounded (g) : ∃ k, ∀ x, price g x ≤ k
  honest : (model).C.Honest
  forecast (r) : (model).Forecast t.test t.U.f r price

include reg header

/-- Numeric formulas on the original trial. -/
theorem story : s.Story t X hx := by
  let a := s.trial t
  have ok := a.lengthy_of_allowed f t.s.T (fun _ => t.allowed)
  have page := (reg.pressure a (Trial.leaf ()) _ ok).printed d H header X hx
  exact
    { degree := (Trial.volume (w := s.score) ()).symm.trans page.degree
      bounded g := by
        obtain ⟨k,hk⟩ := page.bounded g
        exact ⟨k,fun _ => (le_abs_self _).trans (hk _ _)⟩
      honest := page.honest
      forecast r := (a.compatible f t.s.T ()).forecast (page.forecast r) }

include news

private lemma result {L : t.I → Type*} [∀ i, Lattice (L i)]
    [∀ i, Ranked (L i)] [∀ i, BT (L i)]
    {D : Drawer (t.r.station.poses v.a) L} {r} (hr : D.Records t.test r)
    (sd : D.Small t.U.f) :
    (∀ c, D.Tail t.test t.U.f ((model).upstairs c) price) ∧
    D.Absolute t.test t.U.f (∑ i, (model).mass 0 i) v.Unary := by
  have := t.valid.ci
  have rc := Drawer.receipt hr (news.sound t)
  have p := s.story t X hx reg header
  rw [← p.degree]
  exact ⟨fun c => rc.tail sd p.honest p.bounded (p.forecast _ c),
    rc.absolute sd (news.absolute t _) (news.saturation t _)⟩

theorem mean_result :
    (∀ c, t.atMean.Tail t.test t.U.f ((model).upstairs c) price) ∧
    t.atMean.Absolute t.test t.U.f (∑ i, (model).mass 0 i) v.Unary :=
  result s t X hx reg header news (global_records _ _ _ _ _) t.mean_small

theorem eval_result (e) :
    (∀ c, (t.atEval e).Tail t.test t.U.f ((model).upstairs c) price) ∧
    (t.atEval e).Absolute t.test t.U.f (∑ i, (model).mass 0 i) v.Unary :=
  result s t X hx reg header news (eval_records _ _ _ _ _ _) (t.eval_small e)

end Solo
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
