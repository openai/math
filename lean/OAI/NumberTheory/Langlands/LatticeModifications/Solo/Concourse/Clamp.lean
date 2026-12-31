module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Threads
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Clamping to the last card

An anchor is any one-card record compatible with the spot. If on
the last card, its inclusion is an isomorphism. Compare penultimate
anchors (or arbitrary anchors) to the last: the two inclusion arrows
agree after horizontal walk.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Concourse
variable [VelocityKit.{0}] {W : Palace S} {x : Concourse W} {G K L : Face}
  {A : x.Spot G} {B : x.Spot K} {C : x.Spot L} {i j k : x.Pad}

open scoped Classical

private lemma trim (A : x.Spot G) {d : Deck frame} (s : d ⊆ A.d) (ne : d.Nonempty) :
    x.P.ActDeck G d ((x.P.target _).write d A.m.plan) x.width :=
  ⟨⟨A.act.ne,A.act.under.subset s ne, fun _ a => A.act.covers _ (s a)⟩,
   Theme.Patch.write_ok (A.act.ok.toOK.sub A.act.under.valid s),
   A.act.wide⟩

lemma Spot.has_last (A : x.Spot G) : ∃ i, A.Last i := by
  let c := A.d.last
  let i : x.Pad := ⟨c.shape,c.tempo,c.name,(x.P.target _).write {c} A.m.plan⟩
  have r := trim A (Finset.singleton_subset_iff.mpr A.last_mem) (Finset.singleton_nonempty _)
  have pal : G ⊆ c.shape ∧ c.shape ⊆ x.P.face :=
    ⟨A.act.covers c A.last_mem, A.act.under.sub c A.last_mem⟩
  refine ⟨i, ⟨?_, A.last_mem, Agenda.Agree.refl _ _⟩, rfl⟩
  refine ⟨⟨pal,r.under.valid,r.under.valid.tempo, ?_, c, Finset.mem_singleton_self _,rfl⟩,r.ok⟩
  intro b m
  rw [Finset.mem_singleton.mp m]
  exact ⟨c.shape,pal,le_rfl,rfl⟩

variable [Serre.Available.{0}] [W.Installed] [Theme.GrowLaw]

namespace Open
variable (p : x.Open)
include p

lemma roof (A : x.Spot G) :
    ∃ i, x.Fits x.ambient i ∧ i.tempo = A.tempo := by
  obtain ⟨m,r⟩ := (p.ground (Pulp.Thin.self x.P x.ambient)).era.valid.has_stop
    (b := x.ambient) ⟨le_rfl,x.sub⟩ A.tempo_valid 0
  exact ⟨_,r,rfl⟩

variable [DayLaw] [SealLaw] [BookLaw] [BareLaw]

private lemma via_tile (a : A.Anchor i) (b : A.Anchor j) (h : i.card ≤ j.card) (ne : i.card ≠ j.card) :
    x.walk G i j ≫ A.incl j = A.incl i := by
  -- Truncate to the pair.
  have v := A.act.under.valid
  have l : (((x.P.target Index).sector frame G x.P.face).zone ⊤).Link i j :=
    ⟨a.fit,b.fit,⟨h.1,v.sep j.card b.mem i.card a.mem⟩, h.2, fun e => ne (v.names a.mem b.mem e)⟩
  let d : Deck frame := {i.card,j.card}
  have s : d ⊆ A.d := Finset.insert_subset a.mem (Finset.singleton_subset_iff.mpr b.mem)
  let D : x.Spot G := ⟨d,_,A.thin,trim A s (Finset.insert_nonempty ..)⟩
  have u : D.Anchor i := ⟨a.fit, Finset.mem_insert_self .., a.agree⟩
  have y : D.Anchor j :=
    ⟨b.fit, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), b.agree⟩
  have w : D.Weaves A := ⟨.self .., s, Agenda.Agree.refl _ _⟩
  have tile : (((x.P.target Index).sector frame G x.P.face).zone ⊤).Tile i j D.m :=
    ⟨l, ⟨(p.ground A.thin).era.valid.pair_layout l, D.act.ok⟩, u.agree, y.agree⟩
  have step := (p.ground A.thin).step (bareLaw _ x.mode).toBasicLaw tile
  have e : x.walk G i j ≫ D.incl j = D.incl i := step.eq
  rw [← p.incl_next u w, ← p.incl_next y w, ←Category.assoc,e]

private lemma same (t : x.P.Thin G x.ambient)
    (f : x.Fits G i) (g : x.Fits G j) (e : i.card = j.card)
    (agr : Theme.Agree {i.card} i.data j.data) :
    x.walk G i j = (x.stop t g).incl i := by
  -- Jointly prepare j and a twin, fresh name. Compare each of i, j to
  -- the twin, reducing to the distinct-cards lemma.
  have ground := p.ground t
  have v := ground.era.valid
  obtain ⟨n,r⟩ := v.has_stop g.pal g.in_time (j.name + 1)
  let k : x.Pad := ⟨j.pal,j.tempo,j.name+1,n⟩
  have l : (((x.P.target Index).sector frame G x.P.face).zone ⊤).Link j k :=
    ⟨g,r,⟨le_rfl,(v.tempo g.in_time).separated⟩,le_rfl,Nat.ne_of_lt (Nat.lt_succ_self _)⟩
  obtain ⟨m,tile⟩ := v.has_tile l
  have under := ground.era.under tile.station.toLayout
  let D : x.Spot G :=
    ⟨_, m, t, ⟨x.ne t,under.toUnder.mono r.pal.2,
      fun _ s => g.pal.1.trans ((v.pair_active l).covers _ s)⟩,
     tile.station.works,.of_forall fun _ => x.high⟩
  have b : D.Anchor j := ⟨g, Finset.mem_insert_self .., tile.agree₁⟩
  have c : D.Anchor k :=
    ⟨r, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),tile.agree₂⟩
  have a : (x.stop t g).Anchor i := ⟨f, Finset.mem_singleton.mpr e, agr⟩
  have mono : IsIso (D.incl j) := by
    have h : D.tempo ≤ (x.stop t g).tempo := by
      rw [← (last_stop t g).tempo]
      change D.d.last.tempo ≤ _
      rcases Finset.mem_insert.mp D.last_mem with h|h
      · rw [h]; exact le_rfl
      · rw [Finset.mem_singleton.mp h]; exact le_rfl
    have z := p.iso b.weaves h
    exact z
  have jk : j.card ≤ k.card := ⟨le_rfl, le_rfl⟩
  have ij : i.card ≤ j.card := e.le
  have comp : x.walk G i j ≫ x.walk G j k = x.walk G i k :=
    (p.tracks t).comp f g r ij.1 jk.1
  have next : (x.stop t g).incl i ≫ D.incl j = D.incl i := by
    have z := p.incl_next a b.weaves
    exact z
  rw [← cancel_mono (D.incl j), next, ← p.via_tile b c jk l.card_ne, ← Category.assoc, comp]
  exact p.via_tile (a.extend b.weaves) c (ij.trans jk) (fun h => l.card_ne (e.symm.trans h))

lemma anchor (a : A.Anchor i) (b : A.Anchor j) (h : i.card ≤ j.card) :
    x.walk G i j ≫ A.incl j = A.incl i := by
  by_cases e : i.card = j.card
  · have c : (x.stop A.thin b.fit).Anchor i := by
      refine ⟨a.fit, Finset.mem_singleton.mpr e, (Theme.agree_equivalence _).trans a.agree ?_⟩
      rw [e]
      exact (Theme.agree_equivalence _).symm b.agree
    rw [p.same A.thin a.fit b.fit e c.agree]
    have z := p.incl_next c b.weaves
    exact z
  · exact p.via_tile a b h e

end Open
end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
