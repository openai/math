module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Position
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Tranche
public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-!
# An accepted shot at the station

Crown activation, vertical bill verification and literal annual plates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall AG Supply PIT Filter Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Lander.Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Lander.Tape P V} {b : Album x U}
  {g : Rise l Unit}
  {a : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}
  {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}

variable {c : Census} {s : Shot g}

namespace Positioned

open CategoryTheory.Langlands

variable [Bunker.EstateAPI l.ground]
    (h : Positioned g a z G j sh) (acc : c.accept s.k) (fit : s.D.Fits z)

include h acc fit

lemma session : (s.photo a z G j).Session (c.emblem l) where
  active := (s.k.worthy acc fit).active_plain (h.ordinary ()) h.slots h.fits.legal h.venue
  clear :=
    let ⟨f,hf⟩ := h.focus
    ⟨f,hf.clear h.range,hf.under.covered h.covers⟩

lemma holds {f} (hf : a.InFocus f) :
    KH.Holds (c.emblem l) a.d (fun _ => a.t) f s.k.province j where
  honest := (s.k.worthy acc fit).sound.honest
  can := .of_forall fun _ =>
    ⟨a.t, hf.fits, hf.fits.legal.climate (.of_forall fun _ => rfl),
      (s.k.worthy acc fit).sound.magic _ _ h.venue⟩

lemma fit_deposit [LocalCore C] [SemTensor C] [TailTensor C] [Custodian.Period.TillKit]
    (box : x.Mailbox b.H (c.emblem l)) :
    ((s.photo a z G j).till s.X).deposit.Fits b.run.buttons (fun _ => S.clock.totalDim) := by
  have e := box.enlisted h.range
  obtain ⟨f,hf⟩ := h.focus
  exact (e.folio.registered (X := s.X) (h.session acc fit) trivial h.ci
    ⟨_, e.age hf h.ne h.covers⟩ rfl).fits

end Positioned

/-- Formula on the wage axis, with fee `e` at yaw one. -/
lemma Shot.plates (s : Shot g) (a : b.Snap) (z : g.Tags) (G : Face) (j : ℕ)
    {ok : s.k.on s.X} {e : s.k.province.O.Fee}
    (he : e = s.k.fee s.X ok s.cost) (y : ℚ) :
    let till := (s.photo a z G j).till s.X
    let cut := till.deposit.office.duo.cut (s.axis z G a.t y)
    cut false = till.era.annual.plate 0 ((y : ℝ) • e) ∧
    cut true = till.era.annual.lo 0 ((y : ℝ) • e) := by
  intro till cut
  have e1 : till.fee s.v = e := by
    change s.k.bill s.X s.cost = e
    rw [s.k.bill_on s.X ok, he]
  have e2 : till.fee (s.axis z G a.t y) = (y : ℝ) • e := by
    refine (map_rat_smul till.fee y s.v).trans ?_
    exact (congrArg (y • ·) e1).trans (Rat.cast_smul_eq_qsmul ℝ y e).symm
  exact ⟨congrArg (till.era.annual.plate 0) e2, congrArg (till.era.annual.lo 0) e2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
