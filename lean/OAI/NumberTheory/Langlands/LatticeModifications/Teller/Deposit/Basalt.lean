module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gantry.Dawn.VisitRay
public import OAI.NumberTheory.Langlands.LatticeModifications.Quay

/-! # Basalt ray feeding a peg -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}
open Cuisine Cuisine.Quest LongBridge
variable {c : Curtain D.office.lamp (x.lamp m)} (g : Quest.Glass U c)
variable (q : D.Quartz u)

open Cache
variable (i : ((x.stage U).bill F m).seeds.Obj)
    (a : Probe.Line ℚ (F.degrees j))

namespace Quartz

abbrev peg :=
  (((x.stage U).bill F m).plate i (q.wallPen.f.obj a).val).box

abbrev tillVault : Vault D.office.lamp :=
  D.office.rate (D.paint.bill.plate (D.door.obj i) (q.officePen.f.obj a).val)

abbrev payable := (((x.stage U).bill F m).studio.film q.wallPen).live i a

end Quartz

variable [DepositLaw] (h : D.Fits b j)

abbrev Fits.basalt (h : D.Fits b j) : D.Pass :=
  h.welcome (h.served.dawn.loginWith g.down)
variable [DayLaw] [CastLaw]

theorem basalt_ray (pay : q.payable i a) :
    ∃ r : Ray g (q.tillVault i a) (q.peg i a),
      (q.glide (h.basalt g) h).iso i a pay = D.berth.mint.up.mapIso (Welcome.toIso r.iso.symm) := by
  obtain ⟨r,hr⟩ := h.served.dawn.visited g
    (t := (D.paint.bill.plate (D.door.obj i) (q.officePen.f.obj a).val).tag)
    (q.plate (h.basalt g) h pay)
  refine ⟨r, ?_⟩
  rw [hr]
  rfl
variable {B : Batch (x.machine m).N} {v : Vault D.office.lamp}

theorem basalt_transfers (pay : q.payable i a) (r : Ray g v B)
    (f : Tape (x.machine m) (q.peg i a) B) :
    ((q.glide (h.basalt g) h).iso i a pay).hom ≫
        (alloy (h.basalt g)).up.map (mealMap U _ f) ≫ D.berth.mint.up.map r.iso.hom =
      D.berth.mint.up.map ((q.tillVault i a).map v U f) := by
  obtain ⟨s,t⟩ := basalt_ray g q i a h pay
  rw [t, ← s.natural r f]
  let A := D.berth.mint.up
  let k := g.α.map (mealMap U _ f)
  change A.map s.iso.inv ≫ A.map k ≫ A.map r.iso.hom =
    A.map (s.iso.inv ≫ k ≫ r.iso.hom)
  rw [A.map_comp,A.map_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
