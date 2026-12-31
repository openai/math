module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Shard
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReturnLaw.Return
public import OAI.NumberTheory.Langlands.LatticeModifications.SunTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Scalar

/-!
# The scalar sun of a paid display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.Push.Glint

-- Avoid expensive definitional reductions of dg composites
set_option backward.isDefEq.lazyProjDelta false
open DG _root_.CategoryTheory

variable {ι : Type} {S : Test ι} {m : S.Push} {f} {s : 𝟭 _ ⟶ f}
    (g : m.Glint f s) {C : DGCat.{0}}

theorem ladder {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {p q} {a : p ⟶ p} {u : p ⟶ q} {v : q ⟶ p} (k : u ≫ v = a)
    {x} {b : F.obj p ⟶ x} {i : x ⟶ F.obj q} {t : x ⟶ F.obj p}
    (hb : b ≫ i = F.map u) (ht : t = i ≫ F.map v) : b ≫ t = F.map a := by
  rw [ht, ← Category.assoc, hb, ← k, Functor.map_comp]

lemma roundTrip [PushLaw] {η} {e : (m.mark C).T ≅ (S.Rep C).eta}
    (h : g.Returns η e) (X : (S.Rep C).Obj) {p} {a : p ⟶ p}
    (k : s.app p ≫ η.app p = a) :
    ((S.observe C).map ((m.mark C).arrow X ≫ atV e.hom X)).app p =
      ((S.observe C).obj X).map a := by
  rw [Functor.map_comp, NatTrans.comp_app]
  exact ladder ((S.observe C).obj X) k (g.mark X p) (g.unmark h X p)

end OAI.NumberTheory.Langlands.LatticeModifications.Test.Push.Glint

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT DG Wall _root_.CategoryTheory
open scoped Ac

set_option autoImplicit false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    (b : Berth M D Q)

local notation "E" => b.B.edict
local notation "T" => b.B.test

/-- Glint with a return unit whose packet arrow pays the same literal sun. -/
structure Sunshaft (d : Q.E) (c : Sun M) where
  spoke : (E).LitSpoke c (b.bill d)
  glint : b.Glint d
  unit (C : DGCat.{0}) : ((b.relief d).mark C).T ≅ ((T).Rep C).eta
  returns (C) : glint.probe.Returns spoke.toLitArc.ray (unit C)

variable {b} {d : Q.E} {c : Sun M} {n : ℕ}

omit [Finite σ] in
theorem sunshaft [Test.ReturnLaw] [ReliefAPI]
    (s : (E).LitSpoke c (b.bill d)) : Nonempty (b.Sunshaft d c) := by
  have p : ∃ g : (b.relief d).Glint _ (s.basic.leans.fly s.eff),
      ∀ C : DGCat.{0}, ∃ i : ((b.relief d).mark C).T ≅ ((T).Rep C).eta,
        g.Returns s.toLitArc.ray i := by
    have w := ReliefAPI.bends s.basic
    rw [show b.relief d = w.push s.eff from w.relief s.eff]
    obtain ⟨i,r,t⟩ := Test.ReturnLaw.turn (w.push s.eff) s.toLitArc.ray s.units
    exact ⟨⟨i,r⟩,t⟩
  obtain ⟨g,p⟩ := p
  choose i t using p
  exact ⟨⟨s,⟨_,_,g⟩,i,t⟩⟩

namespace Sunshaft
-- Avoid expensive definitional reductions of dg composites
set_option backward.isDefEq.lazyProjDelta false

variable (s : b.Sunshaft d c)
variable {C : DGCat.{0}}

abbrev step (X : ((T).Rep C).Obj) : X ⟶ X :=
  ((b.relief d).mark C).arrow X ≫ atV (s.unit C).hom X

omit [Finite σ] in
/-- Every representation reads the unit-composite as the glimmer endomorphism. -/
theorem warm [Test.PushLaw] (X : ((T).Rep C).Obj) (p) :
    (((T).observe C).map (s.step X)).app p =
      (((T).observe C).obj X).map ((E).program.arrow p p (c.glimmer _)) := by
  exact s.glint.probe.roundTrip (s.returns _) X (s.spoke.toLitArc.ray_comp p)

variable [CastLaw] {Y : Mint b.B.reader.heart}
    {Z : b.B.seeds.Rep (b.B.test.Rep Y.metal.C).Obj}
    (u : b.Exposure Y Z)
    {x : b.B.seeds.Obj} {p : b.B.edict.Packet}

/-- Tightening at both live ends: same glint identifications. -/
theorem cross (h : b.On n)
    (l : b.B.roll.live x p) (r : b.B.roll.live x (b.behind d p)) :
    ((b.observe Y).map (atV (s.unit _).hom (Z.obj x))).app p ≫ (u.window l).hom =
      (s.glint.tilted u r).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate x (b.behind d p).val)
          (b.B.plate x p.val) (c.glimmer _)) := by
  have k := s.glint.reflect u h (s.returns _) l r (s.spoke.toLitArc.arc_go p) rfl
  erw [Playbill.packetMX, c.wl_glimmer] at k
  exact k

/-- Unit-composite, only one live needed. -/
theorem window [Test.PushLaw] (h : b.On n) (l : b.B.roll.live x p) :
    ((b.observe Y).map (s.step (Z.obj x))).app p ≫ (u.window l).hom =
      (u.window l).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate x p.val) (b.B.plate x p.val) (c.glimmer _)) := by
  have k := u.price h l l (s.spoke.toLitArc.endo_go p)
  rw [Playbill.packetMX, c.wl_glimmer] at k
  have ez : ((b.observe Y).map (s.step (Z.obj x))).app p = _ := s.warm (Z.obj x) p
  rw [ez]
  exact k

end Sunshaft
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT _root_.CategoryTheory DG Wall Supply Emission
open scoped Ac NNRat

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    {D : Deposit (m.station U F) (y.wide W m) Q}
    {b : y.Buttons} {j : ℕ → ℕ}

namespace Fits

variable (h : D.Fits b j)
include h

omit [Serre.Available] in
lemma scalar_ne_zero (o : D.orchard.S) : Q.costs.scalar.val ≠ 0 := by
  intro e
  have k := D.toSalary.fee_scalar h.tiler.toGood 1
  rw [one_smul,e,map_zero] at k
  have := congrFun k o
  exact h.tiler.pos.ne (by simpa using this)

theorem sunshaft [Test.ReturnLaw] [ReliefAPI] [SpokeLaw] [BillingLaw]
    (o : D.orchard.S)
    {r : ℚ≥0} (hr : 0 < r) :
    Nonempty (D.berth.Sunshaft (r • Q.costs.scalar) (D.sun ((r : ℝ) * D.price.depth))) :=
  Berth.sunshaft (h.lights (h.scalar_ne_zero o) hr)

end Fits

namespace Served

variable {n : ℕ} (h : D.Served n)
    {x : D.berth.B.seeds.Obj} {p : D.berth.B.edict.Packet}
    {d : Q.E} {c : Sun (y.machine m)}
    (s : D.berth.Sunshaft d c)

include h s

lemma lease_cross (l : D.berth.B.roll.live x p)
    (r : D.berth.B.roll.live x (D.berth.behind d p)) :
    (D.office.lease D.layer.st).pass false
      (D.gate x (D.berth.behind d p)) (D.gate x p) (c.glimmer _) := by
  have k := h.lease r l (s.spoke.toLitArc.arc_go p)
  erw [Playbill.packetMX, c.wl_glimmer] at k
  exact k

lemma lease_step (l : D.berth.B.roll.live x p) :
    (D.office.lease D.layer.st).pass false
      (D.gate x p) (D.gate x p) (c.glimmer _) := by
  have k := h.lease l l (s.spoke.toLitArc.endo_go p)
  rw [Playbill.packetMX, c.wl_glimmer] at k
  exact k

end Served
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
