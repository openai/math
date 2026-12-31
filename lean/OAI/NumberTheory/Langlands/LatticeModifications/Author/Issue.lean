module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Ride.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Develop
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-!
# Matching fees, syncing deposits and issuing a folio
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album.Snap.Photo

open CategoryTheory.Langlands

variable {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}
  {border : Legend.Patch l}

variable {J : S.Jog}

namespace Ride

variable {c : p₀.legend.O.Fee} {d : p₁.legend.O.Fee}
  (h : p₀.Ride p₁ border J c d)
include h

lemma scale {r : ℝ} (hr : 0 ≤ r) : p₀.Ride p₁ border J (r • c) (r • d) :=
  { h with
    src := h.src.smul hr
    dst := h.dst.smul hr
    fees := fun hj e => congrArg (r * ·) (h.fees hj e) }

open Pillar (addC)

lemma shift {r : ℝ} (hr : 0 ≤ r) : p₀.Ride p₁ border J (addC c r) (addC d r) :=
  { h with
    src := h.src.shift h.here.active.honest.sound hr
    dst := h.dst.shift h.there.active.honest.sound hr
    fees := fun hj e => congrArg (· + r) (h.fees hj e) }
end Ride

abbrev fee (p₀ : a.Photo) (X) : (p₀.counter X).Yaw →+ p₀.legend.O.Fee :=
  (p₀.till X).fee

lemma Session.on_site (h : p₀.Session border) {X} (ok : p₀.stage.book.ok X)
    (c) (z : p₀.B.q.Pair) :
    p₀.quotePair X c z = p₀.fee X c (p₀.B.P.site _ z) := h.active.run ok z _

lemma fee_rat_smul (p₀ : a.Photo) (X) (r : ℚ) (c) :
    p₀.fee X (r • c) = (r : ℝ) • p₀.fee X c := by
  rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

lemma Quotes.fees {X Y w c d} (q : p₀.Quotes p₁ J X Y w c d)
    (h : p₀.Session border) (h' : p₁.Session border) (slot : p₀.j = p₁.j)
    (ok : p₀.stage.book.ok X) (ok' : p₁.stage.book.ok Y)
    {Z} {x : a.t.venue.Pose Z} {y : a'.t.venue.Pose Z}
    (hj : p₀.j ∈ Z) (rel : Terrain.Hashes (fun _ => J) x y) :
    p₀.fee X c (p₀.legend.loc x) = p₁.fee Y d (p₁.legend.loc y) := by
  have at_pair {u v : l.Quake} (e : u = p₀.B.q) (f : v = p₁.B.q) {z : u.Pair} {z' : v.Pair}
      (r : J.Rel z z') :
      p₀.fee X c (p₀.B.P.site u z) = p₁.fee Y d (p₁.B.P.site v z') := by
    subst u; subst v
    rw [← h.on_site ok, ← h'.on_site ok']
    exact q.matches' _ _ r
  change _ = p₁.fee Y d (p₁.B.P.loc p₁.j y)
  change p₀.fee X c (p₀.B.P.loc p₀.j x) = _
  rw [show p₁.B.P.loc p₁.j y = p₁.B.P.loc p₀.j y by rw [slot],
    Province.loc_mem _ x hj, Province.loc_mem _ y hj]
  exact at_pair h.active.eq (slot.symm ▸ h'.active.eq) (rel.pair _)

variable [LocalCore C] [SemTensor C] [TailTensor C] {dimmer : Finset ℕ → ℝ → ℝ}
  {fit : l.Quake → Prop} (bk : Backer b border dimmer fit)
include bk
variable [Pillar.SpringKit] [PeriodKit] [Period.LinkKit]

lemma Session.valid (h : p₀.Session border) {X} (ok : p₀.stage.book.ok X)
    {w c} (l : (p₀.counter X).ledger.live w c) :
    p₀.legend.O.Valid (p₀.fee X c) :=
  ((Period.TillKit.active (h.opened bk ok)).posted.toValid.live l le_rfl).valid

lemma Quotes.ride {X Y w c d} (q : p₀.Quotes p₁ J X Y w c d)
    (h : p₀.Session border) (h' : p₁.Session border)
    (ok : p₀.stage.book.ok X) (ok' : p₁.stage.book.ok Y)
    (n : p₀.Neighbor p₁ J) :
    p₀.Ride p₁ border J (p₀.fee X c) (p₁.fee Y d) :=
  ⟨h, h', h.valid bk ok q.left, h'.valid bk ok' q.right, n.slot, n.jog, n.face,
    n.sub, n.grows, q.fees h h' n.slot ok ok'⟩

variable [StarTensor C] [WindowTensor C] [SailKit]

lemma Quotes.retails {X Y w c d} (q : p₀.Quotes p₁ J X Y w c d)
    (h : p₀.Session border) (h' : p₁.Session border)
    (ok : p₀.stage.book.ok X) (ok' : p₁.stage.book.ok Y)
    (n : p₀.Neighbor p₁ J) :
    (p₀.till X).Retails (M := b.run.years.machine a.m)
      (R := (b.run.years.machine a'.m).R) (p₁.till Y) w c d := by
  have t := q.ride bk h h' ok ok' n
  have nn : 0 ≤ b.W := h.clear.choose_spec.1.booked.pos.le
  refine ⟨q.left, q.right, fun r hr => ?_, (t.shift nn).follows bk⟩
  suffices p₀.Ride p₁ border J (p₀.fee X (r • c)) (p₁.fee Y (r • d)) from this.follows bk
  rw [fee_rat_smul, fee_rat_smul]
  exact t.scale (by positivity)

theorem issue : b.Folio border where
  opened h ok := h.opened bk ok
  registered h ok := h.registered bk ok
  sync h h' ok ok' stocks n q :=
    Period.LinkKit.sync (h.opened bk ok) (h'.opened bk ok')
      (h.clear.choose_spec.1.revisit h'.clear.choose_spec.1 stocks n.grows n.marks)
      (q.retails bk h h' ok ok' n)

end Album.Snap.Photo

omit [GenericKit] in
theorem folioKit [Pillar.SpringKit] [PeriodKit] [Period.LinkKit] [SailKit] :
    FolioKit where
  album bk := Album.Snap.Photo.issue bk

end OAI.NumberTheory.Langlands.LatticeModifications.Author
