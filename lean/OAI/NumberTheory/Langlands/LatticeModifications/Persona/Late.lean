module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Possession
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Invoice

/-!
# Late wages at any ticket

Delayed reading in the single-photo till earns possession.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Supply Author Mandate BoxOffice
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
variable (a : Persona b y)

open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
variable [Serre.Available.{0}]
  (H : Head a.site) (d : Bool) (X : H.D.Rig)

abbrev register := (a.photo H d).passbook X

variable {a H d X}

lemma Signed.active (h : a.Signed H) (d : Bool) (X : H.D.Rig) :
    (H.D.A.alcove (dial H d)).shelf.Active X :=
  ⟨H.ok d X, ((h.page d).fits X (H.ok d X)).healthy⟩

lemma Signed.valid (h : a.Signed H) (d : Bool) (n : Seal.Mode) :
    (a.photo H d).stand.Valid n ((a.site.side d).light (fun _ => S.clock.totalDim)) :=
  fun {_} x => ((h.page d).sends _ x.ok).valid n

open AG AG.Space
variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]

variable [BookLaw] [SealLaw]
  (h : a.Signed H) {n : Seal.Mode} {θ}
  (ticket : (b.run.years.scene U (a.site.side d) a.m).Ticket n
    (a.register H d X).till.home
    (H.counter d X).dir.old (a.register H d X).seed 1 θ)
  {f : Creator (shape H)}

include h ticket

theorem Signed.late_invoice {w} {p : Peak.Invoice (H.counter d X).dir}
    (pay : Owed H d f w p) (Z) :
    (a.register H d X).till.home.late (orthant _) (H.counter d X).dir.old
        (fun Y => p.read (fun s => (a.register H d X).till.register.pay s Y))
        (θ.h.obj Z) = a.possession H d f n w Z :=
  Ordnance.ChartBook.Stand.late_price
    ((h.page d).pays n) (h.valid d n) (h.lights d n).ready (h.lights d n).staffed
    (h.active d X) ticket pay.eligible (fun _ => pay.redeem) Z

theorem Signed.late_slip {m c N r u t} {g : Slip H.D.A (dial H d) X}
    (pay : Honors m c N r u (price H d f) t g) (Z) :
    (a.register H d X).till.home.late (orthant _) (H.counter d X).dir.old
        ((a.register H d X).till.register.pay g.s)
        (θ.h.obj Z) = a.possession H d f n t.weight Z :=
  Ordnance.ChartBook.Stand.late_single_price
    ((h.page d).pays n) (h.valid d n) (h.lights d n).ready (h.lights d n).staffed
    (h.active d X) ticket pay.valid.eligible (fun _ => pay.redeem) Z

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
