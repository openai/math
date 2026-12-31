module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.OasisBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish

/-!
# Garnishing the wheel

Clean stamp XY rectangles, peeled at a mixed packet. A
`Flask` just says a wheel stamp represents a unilateral
portion at every battery that fits. Garnishing carries it
to the XY stamp; the wheel carry is exactly the cuisine
`gravitate` operation here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Cuisine PIT Stereo Supply Tide Filter
open scoped Ac

variable {I : Type} {U : UFrame I}

abbrev Oasis.Dip {M : Machine I} (p : Lamps M) (A : I → Tokens) :=
  ∀ i, (p i).Cut (M.V i (A i))

def Oasis.Flask [Serre.Available.{0}] {M : Machine I} {p : Lamps M}
    (r : Portion U p) (q : Qty) (A : I → Tokens) (u : Oasis.Dip p A) : Prop :=
  ∀ E : Battery M, HasRoom U p (.word A E) →
    morsel U p (garnish p A u E) = r q (.word A E)

-- Also Lamp.wr_eq_fitted in DoorPay, kept low here.
theorem Oasis.wr_cyl {B : Bench} (p : Lamp B)
    (fit : p.eye.Fitted) (h : p.eye.Rich) {X} (U : p.Cut X) (Y) :
    p.wr U Y = fit.port.cyl Y U := by
  classical
  have r : ∃ f : B.Arr X X, (p.eye.map f).range = U := by
    obtain ⟨g,hg⟩ := h.columns U U.incl
    obtain ⟨f,hf⟩ := h.onto (g ≫ₐ U.incl)
    exact ⟨f, by rw [hf, hg, U.range_incl]⟩
  rw [Lamp.wr, dite_eq_left r, p.eye.map_wr, ← fit.wr]
  have k := fit.port.ten.cyl_push (p.eye.map r.choose) Y ⊤
  have top : fit.port.ten.cylSb Y (⊤ : p.Cut X) = ⊤ := fit.port.ten.cyl_top Y
  rw [Mor.push_top, top, Mor.push_top] at k
  exact k.symm.trans (congrArg _ r.choose_spec)

namespace Stereo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}
  (k : Career s U (fun _ => o.sys)) (t : Buoy I B.N.op)

lemma Sight.toss_sup (z : Sight s o.sys) (x y : z.wheelSb) :
    z.shot.toss (x ⊔ y) = z.shot.toss x ⊔ z.shot.toss y := by
  unfold Shot.toss
  rw [← Mor.push_sup]
  exact congrArg _ (z.socket.ten.cyl_sup _ (z.socket.tag x) (z.socket.tag y))

namespace Career

local notation "M" => k.lot.M
local notation "p" => k.lot.v.lamp
local notation "z" => k.radio t

abbrev oar : Battery M := fun i => k.lot.wires i (t.aux i)

lemma cylinder_eq (i) {X} (v : ((p) i).Cut X) (Y) :
    ((p) i).wr v Y = ((z) i).socket.cyl Y v :=
  Oasis.wr_cyl ((p) i) ((k.studio i).x.a.socket (k.studio i).v).fit
    ((k.studio i).x.a.backlit _).rich _ _

lemma garnish_eq (v : Oasis.Dip p t.bag) (i) :
    garnish p t.bag v (k.oar t) i = ((z) i).shot.toss (v i) := by
  rw [garnish,k.cylinder_eq t]
  rfl

lemma carry_eq (x y : I → Tokens) (v : Oasis.Dip p x) {i}
    (c : CatWords (x i) (y i) (t.bag i)) :
    ((z) i).carry c (v i) = gravitate p x y t.bag v i := by
  have m : ((M).book i).mul (x i) (y i) (t.bag i) = ((M).R i).mul c.add := by
    unfold Machine.book Graded.book
    dsimp
    rw [dite_eq_left c.add]
  rw [gravitate,m,k.cylinder_eq t]
  rfl

variable [Serre.Available.{0}] (R L : Finset ℕ)
local notation "x" => Slots.words t.bag R
local notation "y" => Slots.words t.bag L

set_option backward.isDefEq.respectTransparency.types false in
lemma vote_mix
    (ok : ((z).table U).Ok)
    (hx : GarnishLaw (k.st) p R L) (hy : GarnishLaw (k.st) p L R)
    (td : Tandem (k.st) p R L t.fare (t.batch k.lot))
    {fx fy : Portion U p} {px : Oasis.Dip p x} {py : Oasis.Dip p y}
    (ux : Oasis.Flask fx (t.fare.onSlots R) x px) (uy : Oasis.Flask fy (t.fare.onSlots L) y py)
    {v : (z).Domain}
    (wheel : ∀ᶠ i in U.f, ∃ c : CatWords ((x) i) ((y) i) (t.bag i),
      v i = ((z) i).shot.toss (((z) i).carry c (px i) ⊔ ((z) i).carry c.symm (py i))) :
    ((z).table U).vote v =
      fx.peel R t.fare (t.batch k.lot) ⊔ fy.peel L t.fare (t.batch k.lot) := by
  have TD : Tandem (k.st) p R L t.fare (.word t.bag (k.oar t)) := td
  have ex := hx TD px fx ux
  have ey := hy TD.symm py fy uy
  let gx := garnish p t.bag (gravitate p x y t.bag px) (k.oar t)
  let gy := garnish p t.bag (gravitate p y x t.bag py) (k.oar t)
  calc

    _ = ((z).table U).vote (fun i => gx i ⊔ gy i) := by
      apply Table.congr _ ok
      filter_upwards [wheel] with i h
      obtain ⟨c,e⟩ := h
      dsimp only [gx,gy]
      rw [e, Sight.toss_sup,k.carry_eq t x y px c,k.carry_eq t y x py c.symm]
      rw [k.garnish_eq,k.garnish_eq]
    _ = morsel U p gx ⊔ morsel U p gy :=
      ULPlan.totalSub_sup (plank U p) _ gx gy
    _ = _ := congrArg₂ (· ⊔ ·) ex ey

end Career
end Stereo
end OAI.NumberTheory.Langlands.LatticeModifications
