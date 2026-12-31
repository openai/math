module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista.VistaPrep
public import OAI.NumberTheory.Langlands.LatticeModifications.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# Voucher proof by sliding repads freely past palette entry
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Wall Filigree _root_.CategoryTheory

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

namespace Voucher

open Emission

set_option backward.isDefEq.lazyProjDelta false

variable {W : Palace S} {P : Pulp W}
    {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {cn : Census} {n : ℕ} {A B : Face}
    {I : Type} {U : UFrame I}

omit [Reamp] [Serre.Available] in
lemma trim (e : P.Brief z B n k cn) (t : P.Thin A B) :
    P.Brief z A n k cn :=
  { e with sub := t.sub.trans e.sub, slots := t.slots.trans e.slots }

variable [W.Installed] [Solo.Desk W]

lemma ground (e : P.Brief z A n k cn) (U : UFrame I) :
    (P.seat.years I).Ground (U := U) ⊤ (P.seat.dials I)
      P.degree (P.patch I) A P.face :=
  ⟨(e.viable.duty.dawn U).sunrise ⊤, e.ne, e.sub⟩

lemma gate (p : Bias W cn) (c : Seal.Mode) (e : P.Brief z B n k cn)
    (t : P.Thin A B)
    {i : P.SeatPad U} (f : (P.patch I).Fits ⊤ B P.face i) :
    (bareDepot W.bg.N.op c).Gate U (P.seat.years I) (P.seat.dials I)
      P.degree A B i.data := by
  obtain ⟨_, _, _, _, far⟩ := exists_branch U
  have awake := e.viable.duty.toAwake
  exact ⟨t.sub, t.slots,
    ((Pulp.rankDeck ((sector_sub t.sub).apt f) (trim e t).ne).age awake).grown,
    ((Pulp.rankDeck f e.ne).age awake).grown,
    ((p.cut e t).rank c far f).admits⟩

variable [HaveLocale] [Payroll W]
    [Theme.GrowLaw] [BareLaw] {r : Reservoir} {D : Daylight S}

theorem prove (pr : Prize W r cn D) (p : Bias W cn) :
    Voucher W r D cn where
  brief h _ s := Vista.brief pr h s
  comp {P} {_} {_} {_} {_} {_} {A} {B} {C} e t u c {I} {U} {i} {j} {m} hi hj hm a b := by
    have v : P.Thin A C := by
      refine ⟨t.sub.trans u.sub, t.slots.trans u.slots, ?_⟩
      obtain ⟨x, y, h, k⟩ := t.axes
      obtain ⟨w, g, l⟩ := u.hem h
      exact ⟨x, w, g, k.trans l⟩
    refine ⟨v, ?_⟩
    have m' := (sector_sub u.sub).apt hm
    let D := bareDepot W.bg.N.op c
    let walk (F : Face) (i j : P.SeatPad U) :=
      D.walk (P.seat.years I) (P.patch I) F P.face i j
    let ent := D.enter U (P.seat.years I)
    have l := (bareLaw W.bg.N.op c).toBasicLaw
    have gate₁ := gate p c (trim e u) t m'
    have sq : ent A B j.data ≫ walk B j m =
        walk A j m ≫ ent A B m.data :=
      ((ground (trim e u) U).walk_enter l t.sub (trim e v).ne t.slots
        hj m' b gate₁.admits).w
    have ww : walk A i j ≫ walk A j m = walk A i m :=
      ((ground (trim e v) U).tracks l).comp
        hi ((sector_sub t.sub).apt hj) ((sector_sub v.sub).apt hm) a b
    have ee : ent A B m.data ≫ ent B C m.data = ent A C m.data :=
      l.base.enter_comp gate₁ (gate p c e u hm) (gate p c e v hm)
    change (walk A i j ≫ ent A B j.data) ≫ walk B j m ≫ ent B C m.data =
      walk A i m ≫ ent A C m.data
    rw [Category.assoc, ← Category.assoc (ent ..), sq, Category.assoc, ee,
      ← Category.assoc, ww]

end Voucher
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
