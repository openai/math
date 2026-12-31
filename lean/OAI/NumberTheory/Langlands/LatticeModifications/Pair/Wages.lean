module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor

/-!
# Reading on a width slot

For verification of P4 `pair:exchange`: the pairing uses actual
width evaluations. E.g., in reading via repeated left boxes
(cf. MS4 pairing 604), one may use a grid; an entry may
be a finite batch of width slots. Hence these equations identifying
the spectator reading at an individual width slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

namespace Batch

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {x : Hall S}

def wagesWire : (B : Batch x) → (i : B.Ix) → Mor (x.wire (B.term i)) B.atom.wire
  | .unit _, _ => aid _
  | @Batch.sum _ _ _ _ _ _ _ terms, i => bipro.incl (fun j => x.wire (terms j)) i

def wagesSlot : (B : Batch x) → (i : B.Ix) → AT (x.view (B.term i)) B.atom.view
  | .unit _, _ => .id _
  | @Batch.sum _ _ _ _ _ _ _ terms, i => afSum.incl (fun j => x.view (terms j)) i

lemma wages (B : Batch x) (b : S) (i : B.Ix) :
    x.real.map (B.wagesWire i ▷ₐ b) ≫ₐ (B.atom.run b).hom =
      ((x.atom (B.term i)).run b).hom ≫ₐ (B.wagesSlot i).app (x.w b) := by
  cases B with
  | unit q =>
    change x.real.map (aid _ ▷ₐ _) ≫ₐ _ = _ ≫ₐ aid _
    rw [Mor.seq_aid, tMap_aid, AF.map_aid, Mor.aid_seq]
    rfl
  | sum t => exact Atom.incl_weigh _ _ _
end Batch

namespace Illum.Wages

open CategoryTheory.Langlands

open Emission Supply DG

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable {g : Focus O} {a : O.Scope} {e : Spool f U}
variable (k : Mount e g) (r : Lens g) (op : a.Open)

/-- Spectator functor used in the hall agrees even on arrows. -/
lemma world_map {b c} (t : Mor b c) :
    (k.hall r op).w.map t = k.world.map t :=
  Periscope.lift_passive (k.setup r op).ok.static (k.setup r op).ok.detects t

/-- Spectator reading at a width. -/
lemma run (q : a.Eye) (b : f.A U) :
    ((k.hall r op).atom q).run b = k.read r q.p q.live b :=
  rfl

/-- At unit spectator we recover the naked reading, via the "chair"
(the right unitor of spectator action on the seed object). -/
lemma run_chair (q : a.Eye) :
    (((k.hall r op).atom q).run (tUnit _)).hom ≫ₐ
      (g.Γ q.p).map (k.setup r op).chair.hom =
    (f.see U).map (tRUnit _).hom ≫ₐ (r.read q).hom :=
  (k.peek r q.p q.live).go_unit e.q

/-- The spectator identification used at this label of the booth.
Compatibility with reading at a single width slot
through the inclusions. -/
lemma slot (floor : Booth (k.hall r op).batch) (l : floor.Label) (b : f.A U) :
    let B : Batch _ := floor.idx l
    ∀ i : B.Ix,
      let q : a.Eye := B.term i
      (f.see U).map (B.wagesWire i ▷ₐ b) ≫ₐ (floor.station.seed.run l b).hom =
        (k.read r q.p q.live b).hom ≫ₐ (B.wagesSlot i).app (k.world b) := by
  intro B i
  exact B.wages b i

-- Calculation as in Camera.static.
private lemma read_sees {X Y : f.A U} {d : Mor (f.see U X) (f.see U Y)}
    {u : Mor (k.world X) (k.world Y)} (t : k.cue.Sees O.root d u)
    (p : O.Token) (h : O.fol.roll.live O.root p) :
    (k.read r p h X).hom ≫ₐ (g.Γ p).map u =
      e.toEcho.A.wl (r.cells p h).wire d ≫ₐ (k.read r p h Y).hom := by
  have cp : (k.cue.grow O.root p h Y).Monic := by
    have q := e.shared.scale.exact.map_monic ((tRight_exact Y).map_monic (r.cells p h).mono)
    erw [← (k.read r p h Y).inv_hom_seq (k.cue.grow O.root p h Y), k.grow]
    exact (k.read r p h Y).inv_monic.seq q
  apply cp.cancel.mp
  erw [Mor.seq_assoc, t p h, ← Mor.seq_assoc, k.grow, Mor.seq_assoc, k.grow]
  exact (e.toEcho.A.wl_natural _ _).symm

/-- Compatibility of the spectator reading with the cast of pocket arrows,
even viewed via 'grow' on *all live packets*, not just on the Eyes in use.
Thus one can check further credentials through actual seed multiplier edges
(even for active arrows between installed threads, via Smoke). -/
lemma cast_sees {X Y : Pocket e.toEcho.d (f.zone U)} (u : Mor X Y) :
    k.cue.Sees O.root u.1 ((k.setup r op).stage.cast.map u) := by
  obtain ⟨z, h⟩ := k.plays.static O.root u.1 u.2
  suffices (k.setup r op).stage.cast.map u = z by rw [this]; exact h
  apply (Periscope.lift_reads (k.setup r op).ok.static u).unique _ (k.setup r op).ok.detects
  exact fun i => read_sees k r h i.p i.live

lemma read_cast {X Y : Pocket e.toEcho.d (f.zone U)} (u : Mor X Y)
    (p : O.Token) (h : O.fol.roll.live O.root p) :
    (k.read r p h X).hom ≫ₐ (g.Γ p).map ((k.setup r op).stage.cast.map u) =
      e.toEcho.A.wl (r.cells p h).wire u.1 ≫ₐ (k.read r p h Y).hom :=
  read_sees k r (cast_sees k r op u) p h

end Illum.Wages

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
