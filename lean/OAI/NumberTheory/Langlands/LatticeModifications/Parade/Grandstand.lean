module

public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex
import OAI.NumberTheory.Langlands.LatticeModifications.Showtimes
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Forward comparisons on bare year scenes

On a lane move with Augment and admission, a Sale on the given lanes;
with terrain Jog also panning through any admitted photos.
In case of Pass, a Sale with isomorphism. Like the uses in `../Author/Album/Fly`;
here we want Pan also for given moves and the Sales also without Jog
or weight activation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open CategoryTheory.Langlands

open _root_.CategoryTheory DG
open Supply Lander Author Album Snap _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {f g : Face} {r : ℝ} {c : Seal.Mode}
  [LocalCore C] [SemTensor C] [TailTensor C]
  (en : b.Enlisted border)
include en

private theorem lane_year (la : a.Lane f) :
    b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d f a.m :=
  let ⟨_,ha,_⟩ := la.focus
  en.age ha la.nonempty la.covers

variable [DayLaw] [Serre.Available.{0}]

theorem year_sale (la : a.Lane f) (la' : a'.Lane g)
    (k : Theme.Records.Augment U f a.m g a'.m r) (c) :
    (b.run.years.stage U).Sale c f a.m g a'.m r :=
  (lane_year en la).sale c (lane_year en la') k

theorem year_pass (h : Pass g a a' r) (c) :
    (b.run.years.stage U).Admission c g a.m g a'.m r ∧
    IsIso (b.run.years.next U c g a.m g a'.m) :=
  ⟨(year_sale en h.source h.target h.rate c).admit,
    (lane_year en h.source).incl_iso c (lane_year en h.target) h.rate h.deck h.cofinal⟩

variable [U.CI] [BookLaw] [SealLaw] [PrintLaw]
open Wall
variable [TillLaw] [Collapse.RateTheorem]

theorem year_pan (M : b.Multiplex border) {u : a.Photo} {v : a'.Photo} {J : S.Jog}
    (l : u.Admitted border) (m : v.Admitted border) (jog : J.Runs u.g a.t a'.t u.j)
    (d : a.d ⊆ a'.d)
    (k : Theme.Records.Augment U u.g a.m v.g a'.m r)
    (e : (b.run.years.stage U).Admits c u.g v.g a'.m)
    {X Y} (i : (b.run.years.next U c u.g a.m v.g a'.m).obj X ≅ Y) :
    Matinee.Pan (u.compare v J) (u.g.extendTo v.g) r
      (u.matinee c X) (fun _ => v.matinee c Y) :=
  (M.cinema l c).panDirect (M.cinema m c) k.pos
    ((PrintLaw.ink en.folio).delivers (en.visible _ l) (en.visible _ m)
      (en.neighbor l m jog d k) k e) i

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
