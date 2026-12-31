module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Clings
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Deficit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Twine
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps

/-!
# The socket of peel-compatible reads

P7, pure response shortcut. The initial surface for the ASC engine.
(Characterization doesn’t constrain board data or lenses.)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

/-- The fixed geometric background (before lens laws). -/
public structure Stage (P : k.Peeler) (D : LowDeck k b F) : Prop where
  laws : k.Laws
  peeler : P.Valid
  energy : K.BasicEnergy
  mount : b.Valid
  slot : F.SlotLaw
  deck : D.Good
  clings : D.Clings P
  capture {X : Shape K} {A : Alphabet} {x : k.Ink (b.r.tile A)}
    (hx : k.Read _ X.thick x) (hr : ∀ H, P.Rel H x x) :
    ∃ u : (F.slot X).Cut A, ∀ ⦃w⦄, X.thick.mass < w → D.read u w = x w

public theorem Stage.install (h : Stage P D) (l : F.Lenses) : Stage P (D.install l) :=
  { h with slot := h.slot.install l, deck := h.deck.install l }

def socket (b : MountOp S R) (P : k.Peeler) : Socket k b where
  allows f _ x := k.Normal _ f x ∧ ∀ H, P.Rel H x x

section
variable (hk : k.Laws) (hp : P.Calculus)
include hk hp

theorem allows_resize {f W A x} (hx : k.ReadAbove (b.r.tile A) f x W)
    (hr : ∀ H, P.Rel H x x) :
    (socket b P).allows f A (k.resize (b.r.tile A) f x) := by
  have e := (eventually_gt_atTop (max W f.mass)).mono (fun _ hw ↦ hk.resize_eq _ hx hw)
  exact ⟨hk.resize _ hx, fun H ↦ hp.mono (hr H)
    (e.mono fun _ he ↦ he.le) (e.mono fun _ he ↦ he.ge)⟩

theorem rel_fill (C : R.Bundle) (f H : Profile K.G) : P.Rel H (k.fill C f) (k.fill C f) := by
  refine hp.mono (hp.slot H f C) ?_ (Eventually.of_forall fun _ ↦ le_rfl)
  filter_upwards [eventually_ge_atTop 0] with w hw
  apply hk.slot_mono _ hw
  exact Eventually.of_forall fun z ↦ le_add_of_nonneg_left (H.nonneg z)

open Arith Seat

theorem socket_ok [Ambient R] [Full R] [Trimmed R] [DeficitAPI] : (socket b P).OK where
  normal hx := hx.1
  draw f _ d :=
    allows_resize hk hp (hk.draw ..) (fun H ↦ hp.inf (rel_fill hk hp _ f H) (hp.static H _ _))
  inf hx hy := ⟨{
    read := hk.read_inf hx.1.read hy.1.read
    bot hw := by rw [Pi.inf_apply, hx.1.bot hw, bot_inf_eq] },
    fun H ↦ hp.inf (hx.2 H) (hy.2 H)⟩
  sup hx hy := ⟨{
    read := hx.1.read.sup hy.1.read
    bot hw := by rw [Pi.sup_apply, hx.1.bot hw, hy.1.bot hw, bot_sup_eq] },
    fun H ↦ hp.sup (hx.2 H) (hy.2 H)⟩
  lace p _ hx := ⟨hk.lace_normal p hx.1, fun H ↦ hp.lace p (hx.2 H)⟩
  into m _ _ hx := allows_resize hk hp (hk.read_widen m hx.1.read) hx.2
  crop _ _ _ hx := allows_resize hk hp (hk.above_crop hx.1.read _)
    (fun H ↦ hp.inf (hx.2 H) (rel_fill hk hp _ _ H))
  closed := by
    intro f A x hx u hu e
    obtain ⟨_, hw⟩ := exists_gt f.mass
    refine ⟨hx, fun H ↦ hp.closed hk.toGeneric hx.read hx.read ?_ hw hw (e _) (e _)⟩
    exact Eventually.of_forall fun i ↦ ⟨(hu i).1.read, (hu i).1.read, (hu i).2 H⟩
  fee hf A _ hx := DeficitAPI.nonneg hk.toValid (b.r.neutral A) hf hx.1.read

end

open Arith Seat

public theorem exists_stage [Ambient R] [Full R] [Trimmed R]
    [RawAPI] [PeelAPI] [DeficitAPI] [SocketAPI]
    (hk : k.Valid) (hp : P.Valid) (he : K.BasicEnergy) (hb : b.Valid) :
    ∃ F : Surface K S, ∃ D : LowDeck k b F, Stage P D := by
  have hl := RawAPI.laws hk
  have hc := PeelAPI.calculus hk hp
  obtain ⟨F, D, s, d, r⟩ := SocketAPI.assemble hk hb he (socket_ok hl hc)
  refine ⟨F, D, hl, hp, he, hb, s, d, ?_, ?_⟩
  · intro H X A x
    exact ((r X A _).mpr ⟨x, rfl⟩).2 H
  · intro X A x hx hr
    obtain ⟨u, hu⟩ := (r X A _).mp (allows_resize hl hc hx hr)
    exact ⟨u, fun _ hw ↦ by rw [hu, hl.resize_eq _ hx (max_lt hw hw)]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
