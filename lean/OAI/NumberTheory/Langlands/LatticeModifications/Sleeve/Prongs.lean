module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Capstan
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stage

/-!
# Two prongs of a capstan
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall LongBridge Ministry Custodian Pillar
open Ministry.Floor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {prime : Nat.Primes} {l : S.Scope prime}
    {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
    {r : Roster} {B : Wall.Shape r}
    {x y : Pod B M} {v : Arena B M}

variable [Serre.Available.{0}] {D : Type} {dial : WheelDial v.wheel.U L}
    (b : Booth D dial x y) (p : Duo x y v)
    (Q : Floor v.wheel h e) (π : e.P.O.Prices x.P) (ρ : e.P.O.Prices y.P)


structure Double (a : Bracket x y) : Prop where
  left : e.P.O.Valid (yawRate π a.left.yaw)
  right : e.P.O.Valid (yawRate ρ a.right.yaw)
  screen : dialRate b a =
    Q.screen (e.toll false (yawRate π a.left.yaw) + e.toll true (yawRate ρ a.right.yaw))
  trusted : Trusted v.wheel (dialRate b a) a.box
  live : (b.chest a).Live

omit [Serre.Available] in
private lemma last {st : PIT.Station I} {A T Z m U W}
    (a : OrdMark st U A m) (t : OrdMark st W T m)
    (cat : ∀ᶠ i in st.U.f, CatWords (A i) (Z i) (T i)) :
    Annual.Later st A Z T m :=
  ⟨Payroll.fill_fits cat (a.marked.mono fun _ => And.left) (t.marked.mono fun _ => And.left),
    cat.mono fun _ k => k.eq.symm⟩

omit [Serre.Available] in
lemma yaw_add (a z) :
    yawRate π (a+z) = yawRate π a + yawRate π z := by
  unfold yawRate
  rw [map_add,map_add,map_add]

variable {b p Q π ρ}

lemma capstan {cx : Caller x L} {cy : Caller y L}
    (full : ∀ i, (L i).Full)
    (dbl : ∀ ⦃h : ℚ⦄, 0 < h → ∀ a : Bracket x y, a.Open p h → Double b Q π ρ a)
    (paved : Q.Paved) (left : Q.Reins π false cx) (right : Q.Reins ρ true cy) :
    Capstan b p cx cy where
  full := full
  live _ pos a o := (dbl pos a o).live
  trusted _ pos a o := (dbl pos a o).trusted
  left := by
    intro w a Z z lv win h pos u t ou ot i j _ _ _ _ _ oa ot' cat
    have rate := dbl pos u ou
    rw [rate.screen,(dbl pos t ot).screen,i,j,add_zero,yaw_add]
    exact (paved.pair false (left.win z lv win) rate.left rate.right oa ot' (last oa ot' cat)).1
  right := by
    intro w a Z z lv win h pos u t ou ot i j _ _ _ _ _ oa ot' cat
    have rate := dbl pos u ou
    rw [rate.screen,(dbl pos t ot).screen,
      add_comm (e.toll false _),add_comm (e.toll false _),i,j,add_zero,yaw_add]
    exact (paved.pair true (right.win z lv win) rate.right rate.left oa ot' (last oa ot' cat)).1
