module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.ThreadPolicy
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dichotomy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ribbon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Year epoch: reading on the native graph

Stationary calibration checkpoint (including trimming to Last).
Use with Licence.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open Supply PIT Emission Bonus FullTest

variable {I : Type} {T : Theme I} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]

variable (P : Port K T)

/-- Every native packet-map representative also qualifies in Full.
Thus e.g. if these packets are allowed there too, this gives even an
actual Full-tester map representative on the same packets.
Not a claim of functoriality between packet categories. -/
theorem entry (π : (I → Tokens) → Prop)
    {p q : P.bill.edict.Packet} {f}
    (h : P.bill.edict.program.Go false p.val q.val f) :
    (stock P π).book.Go false p.val q.val f := by
  have asc : Ascending P.bill.edict.st P.bill.edict.toOrders :=
    Office.approves_orders.ascending
  rcases Edict.dichotomy asc q.ok h with e|e
  · exact .zero e
  · exact .invited ⟨e.le.1, Loom.uses h, by simp⟩

/-- Frames read actual matrices. `Cast` includes that `roll.map` reads
the annual `MX` on *any* admitted packet-map representative,
on every live plate. `cash`: on those plates (in particular
on every reading licensed by a `Sightline`) the viewer
lies in the charged step category: no fallback.
All native packets are also eligible packets on Full with free policy.
Agreement of actual evaluations is a separate issue. -/
structure Epoch (s : ℕ → ℕ) : Prop where
  stocked : P.bill.Stocked (P.F.light s)
  cast : P.bill.Cast
  cash i p : P.bill.roll.live i p →
    (P.U.ranked _).ok (P.v.obj (P.bill.plate i p.val).box)
  free p : P.bill.edict.program.ok p → (stock P FullTest.free).book.ok p

variable {P}

lemma passes {p} (h : P.bill.edict.program.ok p)
    {π : (I → Tokens) → Prop} (a : π p.box.use) : (stock P π).book.ok p :=
  ⟨Broad.ofParcel (P.bill.edict.ok_iff.mp h),a⟩

variable (P)
private lemma epoch_of [DayLaw] [CastLaw] {p s d} (h : P.x.Age P.U p s d P.F P.m)
    {π} (w : Surface P s π) :
    Epoch P s := by
  have t : P.bill.Stocked (P.F.light s) := h.prod.toStocked
  refine ⟨t,t.cast,?_,fun q b => passes b True.intro⟩
  intro i q hq
  have g : Glint (stock P π).s P.bill.stamp.mark (P.bill.plate i q.val) :=
    ⟨Meter.ofMarked (t.cast.marked i q),hq⟩
  exact w.detects.bright g


open Touchdown FolioSleeve Filter

variable {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

/-- Inventory-authorised as soon as allowed, approaching and dustless
(as for a single word; not necessarily true for a union of many words). -/
def DryFit (π : (I → Tokens) → Prop) : Prop :=
  ∀ A, Allowed P.U P.H.st.K P.F A →
  ∀ x, HasWidth P.U P.F A x → (∀ᶠ i in P.U.f, (A i).Plain) → π A

/-- Authorized policy for both tester and seed. -/
structure Regalia (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  patch : Nonempty (P.H.Patch fun x => π x.w)
  armed : (stock P π).Arsenal s

namespace DryFit

lemma tailor {t : Tempo P.U} (v : t.Valid) (lit : ℕ → Bool) : DryFit P (tailor t lit) :=
  fun _ _ _ => FolioSleeve.tailor.plain lit v

variable {P}

lemma vertex (h : DryFit P π) (v : P.V) (a : ∀ᶠ i in P.U.f, (v.val.w i).Plain) :
    π v.val.w :=
  h _ v.property.usage.toAllowed _ v.property.width a

lemma packet (h : DryFit P π) {p}
    (b : P.bill.edict.program.ok p)
    (a : ∀ᶠ i in P.U.f, (p.box.use i).Plain ∧
      ∃ j, p.box.use i = word ((p.box i).term j)) :
    (stock P π).book.ok p := by
  have m := P.bill.edict.ok_iff.mp b
  exact passes b (h _ m.allowed _ ((Broad.ofParcel m).toWide.width
    (a.mono fun _ => And.right)) (a.mono fun _ => And.left))

end DryFit

variable {p : P.x.Buttons} {d : Deck P.U} (a : P.x.Age P.U p s d P.F P.m)

include a in
lemma last_fit (c : Card P.U) (one : d = {c}) :
    DryFit P (Last d) := by
  have mem := a.decks.valid.last_mem a.decks.nonempty
  have v := a.decks.valid.tempo _ mem
  have deck : d = {d.last} := by
    subst d
    rw [Finset.mem_singleton.mp mem]
  intro A o x w h
  refine ⟨?_, (FolioSleeve.tailor.plain (fun _ => true) v w h).cheap⟩
  have eq : P.H.st.K =ᶠ[P.U.f] d.kit := a.decks.kit
  filter_upwards [o.valid,eq] with i b e
  rw [e,deck] at b
  simpa [Deck.kit,Deck.tray,Tray.kit,Card.lane] using b

include a in
lemma credentials [DayLaw] [CastLaw] [PaintLaw] [SurfaceLaw] [TreatyLaw] :
    Epoch P s ∧ Regalia P s (Last d) := by
  have t := Touchdown.touch P a
  exact ⟨epoch_of P a (SurfaceLaw.holds P a (PaintLaw.freeArsenal P a)),
    t.1, TreatyLaw.easy P a t.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
