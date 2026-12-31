module

public import OAI.NumberTheory.Langlands.LatticeModifications.SalvageLease
import OAI.NumberTheory.Langlands.LatticeModifications.RoyaltyFilm
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleWard

/-!
# The lease

Obtain print equality by comparing polynomial limits along any Take.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

open scoped Euler.CoeffNorm NNRat

variable {r} {c : Seal.Mode}

private theorem screens {z P'} (az : p₀.stage.book.shelf.Active z) (s : r.Replays p₀ z P')
    (d : p₀.g.light r.grade = S.clock.totalDim)
    {u} (e : (p₀.counter z).dir.Eligible u)
    (y : (Catalog.family V (r.pass p₀.g a c)).bup.pre.Obj) :
    ∀ᶠ j in V.f,
      ((r.shot p₀ j).matinee c (y.1 j)).showAt z u =
      (P' j).film c (p₀.g.light r.grade) (y.1 j) u := by
  let : Module ℚ≥0 (p₀.counter z).dir.desk.E :=
    inferInstanceAs (Module ℚ≥0 (p₀.counter z).E)
  rw [d]
  filter_upwards [s] with j hj
  change (r.pile p₀ z j).film c S.clock.totalDim (y.1 j) u = _
  unfold Scene.Passbook.film
  exact congrArg _ (funext fun k =>
    congrFun (hj.issue c (e.scaleGloss az.healthy.valid k)) (y.1 j))

variable [LocalCore C] [SemTensor C] [TailTensor C]
    [PrintLaw] [AlbumLaw] [BookLaw] [Price.InitialAPI] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    [Custodian.Period.TillKit] [Recovery.FlightLaw]

theorem OnStage.archived (h : r.OnStage border) (hp : p₀.Admitted border)
    (c : Seal.Mode) : r.Archived p₀ c := by
  have p := h.playbill hp c
  refine ⟨p, AlbumLaw.archive c (h.toTurning.photo_choir hp), fun ok s => h.toTurning.recovery hp ok s c, ?_⟩
  intro z P' l az s rev X
  let : Module ℚ≥0 (p₀.counter z).dir.desk.E :=
    inferInstanceAs (Module ℚ≥0 (p₀.counter z).E)
  have f := h.toTurning.recovery hp az.1 s c
  refine ⟨scroll f.fleet (l.obj X), ⟨?_,?_⟩, rfl, rfl⟩
  · intro u e
    obtain ⟨y,t⟩ := p.take X
    have a := (p.retrospective t).movie az e
    have b := rev.film_limit f.toIntact f.fleet y t.some e
    have d : p₀.g.light r.grade = S.clock.totalDim := by
      rw [Face.light,hp.active.slots,Finset.sum_singleton]
    exact tendsto_nhds_unique_of_eventuallyEq a b (screens az s d e y)
  · exact f.fleet.league.ward_zero (f.fleet.league.lift _) (rev.ward X)

variable [DayLaw]

theorem OnStage.lease (h : r.OnStage border) (clear : P.ClearSkies) :
    r.Lease border :=
  ⟨h, fun hp => h.archived hp, fun e => h.passage e clear⟩

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Producer.salvage {H}
    (h : x.Producer H border) (clear : P.ClearSkies) :
    x.Salvage H border :=
  ⟨h, fun v hw => (onStage_schedule h v inferInstance hw).lease clear⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
