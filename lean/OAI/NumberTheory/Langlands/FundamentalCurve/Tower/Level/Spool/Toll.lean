module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Lot
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Workshop

/-!
# Paying tolls on the grid from machine gates
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit]
open scoped BenchKit
open Wires.Denoms
variable [Pattern.CylRules L.ground.K]
variable {J : Type} {τ : J → L.Z} {S : Set L.Z}
variable {R P : Type} [Ring R] [Algebra B.k R] {m : Market L J R P}

namespace Spool

/-- A gate. -/
public structure Loop (X : L.Spool) (a b : Disc S) (d : L.Z → Mor X.gen X.gen) : Prop where
  gap : a.Inside b
  pos : X.Pos
  tests : X.Tests X a.face d
  cuts : X.Cuts X b.face d

/-- Quote every gate on both sides, with slack. -/
public structure Toll [LE P] [Zero P] (m : Market L J R P) (τ : J → L.Z)
    (lo hi : Disc S → P) : Prop where
  invites : Invites m τ
  off (j) : τ j ∉ S
  lo0 : lo 0 ≤ 0
  hi0 : hi 0 ≤ 0
  bid {X : L.Spool} {g} {a b p q : Disc S} (h : X.Loop a b g)
    (u : (Op J X)ˣ) : u.val = X.tap τ g → p.Inside a → b.Inside q →
      m.Bid (u⁻¹).val (lo p) ∧ m.Bid u.val (hi q)


variable [L.denoms.Workshop]

theorem find {a b : Disc S} (e : a.Inside b) (n : b ≠ 0) :
    ∃ (X : L.Spool), ∃ g, X.Loop a b g := by
  obtain ⟨r⟩ := Workshop.gate (D := L.denoms) a.prof e.2 b.prof (mt Disc.eq_zero.mp n)
  let X := hard L r.X
  let f := fun x => X.recv X (r.op x 1)
  have v : L.denoms.Blade b.face (fun x => r.op x 1) :=
    blade r.has (fun _ => rfl)
  have t : L.denoms.Rings a.face (fun x => r.op x 1) :=
    Admits.rings (show L.denoms.Admits r.op from r.has.binary _) r.tests (fun _ => rfl)
  have z : X.dispatch X f = fun x => r.op x 1 :=
    funext fun x => X.send_recv X (v.sends.strict x).rat
  have hx : 0 < L.wires.size X.tag := r.pos
  rw [X.size_tag] at hx
  exact ⟨X,f,e,hx,by rwa [Tests,z], by rwa [Cuts,z]⟩


variable [AddCommMonoid P] [LE P] {lo hi : Disc S → P} (t : Toll m τ lo hi)

include t

lemma Toll.prices {p q : Disc S} (e : p.Inside q) (n : q ≠ 0) :
    PriceLow m τ q.face (lo p) ∧ PriceHigh m τ p.face (hi q) := by
  obtain ⟨_,a,b,h⟩ := e.middle_ne n
  obtain ⟨_,k,l⟩ := a.middle
  obtain ⟨_,_,g⟩ := find (L := L) l h
  obtain ⟨u,r⟩ := (g.cuts.stamp g.tests).isUnit (fun j => Disc.off _ (t.off j))
  obtain ⟨i,j⟩ := t.bid g u r k b
  exact ⟨PriceLow.of u r g.cuts b i, PriceHigh.of u r g.pos g.tests k j⟩

variable {X : L.Spool} {d : L.Z → Mor X.gen X.gen} (hm : m.Valid)
include hm

omit t [Pattern.CylRules L.ground.K] [L.denoms.Workshop] in
lemma price_zero (hx : X.Pos) : PriceHigh m τ 0 0 := by
  let f : L.Z → _ := fun _ => aid X.gen
  have s : L.denoms.Sends (X.dispatch X f) := by
    unfold dispatch f
    rw [X.send_aid]
    exact Sends.horizontal (L.wires.clear_aid X.tag).strict
  refine PriceHigh.of 1 (show (1 : Op J X) = X.tap τ f from rfl) hx s.rings_zero
    Pattern.zero_envelope ?_
  exact Market.Lower.bid hm hx (hm.lower_cash (one_mem _)) (one_mul _)


public theorem Toll.lower {p q a b : Disc S} (e : p.Inside a) (e' : b.Inside q)
    (hx : X.Pos) (s : X.Stamp a.face b.face d)
    (u : (Op J X)ˣ) (eu : u.val = X.tap τ d) :
    m.Lower u.val (lo p) ∧ m.Lower (u⁻¹).val (hi q) := by
  constructor
  · rw [eu]
    by_cases h : a = 0
    · obtain rfl : p = 0 := not_not.mp (mt e.ne (not_not.mpr h))
      exact Market.Lower.mono hm (hm.lower_cash (t.invites s.tests.crafted)) t.lo0
    · exact s.tests.lower t.invites hx (t.prices e h).1
  · by_cases h : q = 0
    · obtain rfl : b = 0 := not_not.mp (mt e'.ne (not_not.mpr h))
      subst q
      exact Market.Lower.mono hm (s.lower_inv t.invites hx u eu (price_zero hm hx)) t.hi0
    · exact s.lower_inv t.invites hx u eu (t.prices e' h).2

end Spool

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
