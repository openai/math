module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-! # Billing through an earlier palette

The link is the same as in `Transit`: cross by the
isomorphic bridge, then widen through the ticket at the joint.
Compatible with wages for the comparison of a joint quote.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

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

open Snap ChartBook.Bounty

abbrev Via (f g : Face) (a : b.Snap) (c : Seal.Mode) :=
  (r.hall f a).Vehicle c (r.finale g a c) (f.route g) (r.priceCast f a g a c) 1

namespace Turning

open CategoryTheory.Langlands

variable {r} {f g : Face} {j : ℕ} {J : S.Jog} {k : ℝ}
variable [LocalCore C] [SemTensor C] [TailTensor C] [DayLaw] [BookLaw]
    [AlbumLaw] [PrintLaw] [SealLaw] [Price.InitialAPI] (h : r.Turning border)
    {c : Seal.Mode}

include h

theorem paid {ψ} (b : r.Bridge border f j J a a' c k ψ)
    (l₀ : a'.Lane f) (l₁ : a'.Lane g) (sub : f ⊆ g)
    (s : f.slots = {j}) (s' : g.slots = {j})
    {B : Forecourt l} {O : B.Stage f}
    (o : O.Active border a.t j)
    {q : l.Quake} {hs : q.SoundWave} {A : Ordnance (q.form hs)}
    {T : q.Table hs A} (wo : T.Worthy border) (eq : a'.t.venue.quake j = q) :
    ∀ {X Y}, r.Via f g a' c (ψ.obj X) Y →
      PaysToward ((a.angle j O).compare (a'.joint j g T) J) (f.extendTo g)
        (r.bill (a.angle j O) c) (r.bill (a'.joint j g T) c) k X Y := by
  have aug : Theme.Records.Augment U f a'.m g a'.m 1 := .self _ sub (s.trans s'.symm)
  have y₀ := wo.active s l₀.fits.legal eq
  have x : (a'.joint j f T).Admitted border := l₀.admitted y₀
  have y : (a'.joint j g T).Admitted border := l₁.admitted (wo.active s' l₁.fits.legal eq)
  have off : (r.bill (a'.joint j f T) c).Offers Eq (f.extendTo g)
      (r.bill (a'.joint j g T) c) (r.priceCast f a' g a' c) := by
    refine Duet.enlarge (h.offer x y aug c (J := .still)
      ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩ (fun _ u => u)) ?_
    rintro _ _ ⟨_,_,⟨_,e⟩,rfl,rfl⟩
    exact congrArg _ (eq_of_heq e)
  intro X Y trip
  have sale := h.sale l₀ l₁ aug c
  refine ((b.delivers o y₀).paysToward (h.pays x c).toStable b.passport.pos.ne'
    (.refl (ψ.obj X))).widen (off.paysToward sale.source.ready sale.source.staffed
      sale.license (h.pays y c).toStable trip) ?_
  intro d Z n l
  have smaller : (T.book f (a'.t.sched.paint f)).shelf.Active Z := by
    have ok : (T.book f (a'.t.sched.paint f)).ok Z := by
      rw [wo.ok _ _ g (a'.t.sched.paint g)]
      exact n.ok
    exact ⟨ok, y₀.healthy ok⟩
  exact ⟨Z,smaller,ChartBook.rebook sub (wo.matching _ sub Z) smaller n l⟩

end Turning
end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
