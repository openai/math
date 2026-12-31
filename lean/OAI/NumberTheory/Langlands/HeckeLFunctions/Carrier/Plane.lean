module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Cell
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Height
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price.PriceAdd
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-! Many-leg carriers on wire systems. Plane is a desk equipped with colors
and placements of unary Hilbert space. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms _root_.CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

open Scope Shadow
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {n : ℕ}
  {k : Type} [Field k] [Points k]

structure Plane (S : Scope C) (k : Type) [Field k] [Points k] (n : ℕ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  D : S.Desk k
  r : S.Flares n
  laws : (D.W r.total).Laws
  beam (i) : (D.W (r.beam i)).Laws
  I (i : Fin n) : H →ₗᵢ[ℝ] (D.meter (r.beam i)).St D.m

namespace Plane

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Plane S k n H)

abbrev W := P.D.W P.r.total
abbrev W' (i) := P.D.W (P.r.beam i)
abbrev F (i) := P.D.F (P.r.beam i)
abbrev m (i) := P.D.meter (P.r.beam i)

instance instLaws : P.W.Laws := P.laws
instance instLaws' (i) : (P.W' i).Laws := P.beam i

abbrev stand : Stand n H where
  St i := (P.m i).St P.D.m
  I := P.I

structure Valid : Prop where
  priced : Priced P.W
  color i : Priced (P.W' i)
  stable i : (P.F i).WireStable (P.m i)

variable {X Y : P.W.C}

theorem rat_iff (x : P.W.End X) :
    (P.W.meter X).rat x ↔ ∀ i, ((P.W' i).meter X).rat x := P.r.rat

theorem rat (a : Cell P.W X) (i) : ((P.W' i).meter X).Rational a.act :=
  fun x => (P.rat_iff _).mp (a.rat x) i

abbrev disk (a : Cell P.W X) : Disk k P.stand where
  R := a.R
  a := ∑ i, fee ((P.W' i).meter X) a.act
  fee i := fee ((P.W' i).meter X) a.act
  v i := (P.F i).vWire (P.m i) X a.act

abbrev disks (a : Cells P.W) := P.disk a.2

abbrev height := Carrier.height P.disks

end Plane

variable [Points.HeightAPI k]

theorem fee_q {L : Type} [Ring L] [Algebra k L] {R : CommAlgCat.{0} k}
    {m : Meter k L} (h : m.Priced) (many : Trop.ManyUnits k R) {ρ : R →ₐ[k] L}
    (hr : m.Rational ρ) : (fee m ρ).q = m.q ρ := by
  have := h.regular
  have := h.carries
  exact (hr.ok.q_eq_price many).symm

namespace Plane.Valid

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : Plane S k n H} (h : P.Valid)
  {X Y : P.W.C}
include h

theorem q (a : Cell P.W X) (i) :
    ((P.disk a).fee i).q = ((P.W' i).meter X).q a.act :=
  fee_q (h.color i _ a.pos) (a.many h.priced) (P.rat a i)

theorem disk (a : Cell P.W X) : (P.disk a).Valid where
  many := a.many h.priced
  price := Trop.Price.sum_apply _ _
  bound i p := by
    rw [h.q]
    exact (h.stable i).bound a.pos (P.rat a i) _

omit [Points.HeightAPI k] in
theorem left (a : Cell P.W X) (p : 0 < P.W.size Y)
    (c : Cell P.W (X ⊗ₒ Y)) (f : a.R ⟶ c.R)
    (e : ∀ x, c.act (f x) = KEnd.left _ X Y (a.act x)) :
    (P.disk a).Moves (P.disk c) f where
  fee i := same_fee (h.color i _ a.pos) (h.color i _ c.pos) (a.many h.priced)
    (P.rat a i) (P.rat c i) f fun x => by
      rw [e]
      exact height_left (P.W' i) (P.rat a i x) p
  vec i x := by
    refine ((h.stable i).comp c.pos (P.rat c i) f x).symm.trans ?_
    rw [show c.act.comp f.hom = (KEnd.left _ X Y).comp a.act from AlgHom.ext e]
    exact (h.stable i).left a.pos p (P.rat a i) x

omit [Points.HeightAPI k] in
theorem right (p : 0 < P.W.size X) (b : Cell P.W Y)
    (c : Cell P.W (X ⊗ₒ Y)) (f : b.R ⟶ c.R)
    (e : ∀ y, c.act (f y) = KEnd.right _ X Y (b.act y)) :
    (P.disk b).Moves (P.disk c) f where
  fee i := same_fee (h.color i _ b.pos) (h.color i _ c.pos) (b.many h.priced)
    (P.rat b i) (P.rat c i) f fun y => by
      rw [e]
      exact height_right (P.W' i) (P.rat b i y) p
  vec i y := by
    refine ((h.stable i).comp c.pos (P.rat c i) f y).symm.trans ?_
    rw [show c.act.comp f.hom = (KEnd.right _ X Y).comp b.act from AlgHom.ext e]
    exact (h.stable i).right p b.pos (P.rat b i) y

omit [Points.HeightAPI k] in
theorem combine (a b : Cells P.W) :
    ∃ c, (∃ f, (P.disks a).Moves (P.disks c) f) ∧ ∃ g, (P.disks b).Moves (P.disks c) g := by
  obtain ⟨X, a⟩ := a
  obtain ⟨Y, b⟩ := b
  obtain ⟨c, f, e⟩ := combines P.W h.priced a b
  exact ⟨⟨_, c⟩,
    ⟨Meter.left a.R b.R ≫ f, h.left a b.pos c _ fun x => (e.agrees _).trans (product_left ..)⟩,
    Meter.right a.R b.R ≫ f, h.right a.pos b c _ fun y => (e.agrees _).trans (product_right ..)⟩

/-- Criterion for producing an anchored wire. -/
theorem system (hn : 0 < n)
    (single : ∀ i, ∃ a, ∀ x, ‖(P.disks a).j (Legs.single ℝ i x)‖ = ‖x‖) :
    System P.disks := by
  refine ⟨fun _ => h.disk _, h.combine, ?_⟩
  let covers a i := ∀ x, ∃ p, (P.disks a).Definite (Legs.single ℝ i x) p
  have mono {a b f} (m : (P.disks a).Moves (P.disks b) f)
      (i) (c : covers a i) : covers b i := by
    intro x
    obtain ⟨_, hp⟩ := c x
    exact ⟨_, m.shift.definite (h.disk _) (h.disk _) hp⟩
  have finite (s : Finset (Fin n)) : ∃ a, ∀ i ∈ s, covers a i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, _⟩ := single ⟨0, hn⟩
      exact ⟨a, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, ha⟩ := single i
      have ca : covers a i := fun x =>
        ⟨_, (h.disk _).def_of_norm ((ha x).trans (Legs.norm_single ..).symm)⟩
      obtain ⟨b, cb⟩ := ih
      obtain ⟨d, ⟨_, m⟩, _, m'⟩ := h.combine a b
      refine ⟨d, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mono m _ ca
      · exact mono m' _ (cb j hj)
  obtain ⟨a, c⟩ := finite Finset.univ
  refine ⟨a, (h.disk _).anchored_of_single fun i x => ?_⟩
  obtain ⟨_, hp⟩ := c i (Finset.mem_univ _) x
  rw [← (h.disk _).eq_j hp, hp.norm, Legs.norm_single]

end Plane.Valid
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
