module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar.Taxi
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

/-! # The right-bracketed aprons and their squares -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

open scoped Ac
open _root_.CategoryTheory DG Punch

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {T : Type} [SmallCategory T]
    {B : Playbill M D ι} {G : Graph} {X : Punch B G T}
    {o : Office M D} {a b : Stamp M}

def ramp (X : Punch B G T) (d : Batch M.N) : Apron X where
  sheet x := x.endCell d
  move {x y} u := ((x.reel d).inv.seq (u.atBatch d)).seq (y.reel d).hom

structure Tower (o : Office M D) (X : Punch B G T) : Prop extends
  Base o B.edict B.reader, X.Taut

namespace Tower
variable (s : Tower o X) {x y : X.Dot} {c d : Batch M.N}
include s

theorem seed_clear {x y} (e : B.seeds.edge x y) :
    Clear B.edict (B.grove.mx _ e) := by
  cases e with
  | horizontal e _ =>
    unfold Clear
    rw [← s.setup.guard, ← s.setup.station]
    exact e.legal.accepts.mono fun _ h _ _ _ => h
  | vertical v _ =>
    exact s.guard.mono fun i c _ _ _ => c.identity ((B.grove.grain v).atom i)

theorem clear (u : X.Edge x y) (d : Batch M.N) : Clear B.edict (u.atBatch d) := by
  cases u with
  | nav i f =>
    exact ((s.ruler.go f).guard s.guard (fun h => h.2.2)).wl s.guard _
  | stroke e t =>
    exact ((s.seed_clear (X.seeds.map e)).wl s.guard _).wr s.guard _

theorem allows_gate (a) : (gate X a).Allowed :=
  fun u => by
    have h := s.clear u a.batch
    rw [u.at_stamp] at h
    exact h

theorem reel (x : X.Dot) (d) : (x.reel d).Guarded B.edict.guard B.edict.st.U :=
  Rib.guarded_assoc s.guard ..

theorem allows_ramp (d) : (ramp X d).Allowed :=
  fun {x y} u => (((s.reel x d).inv s.guard).seq s.guard (s.clear u d)).seq s.guard
    ((s.reel y d).hom s.guard)

omit s in
theorem gate_square (a) (u : X.Edge x y) :
    ((u.map a).seq (y.reel a.batch).hom).Same B.edict.st.U
      ((x.reel a.batch).hom.seq ((ramp X a.batch).move u)) := by
  rw [← u.at_stamp]
  change MX.Same _ ((u.atBatch a.batch).seq (y.reel _).hom)
    ((x.reel a.batch).hom.seq (((x.reel _).inv.seq (u.atBatch _)).seq (y.reel _).hom))
  rw [← MX.assoc, ← MX.assoc, Rib.hom_inv, MX.id_seq]

variable (f : Tape M c d)

omit s in
theorem turn_square (x : X.Dot) :
    (x.reel c).hom.seq (wing f x.body.box) =
      (x.kick (steady f)).seq (x.reel d).hom :=
  Rib.assoc_left _ _ _

omit s in
theorem unturn_square (x : X.Dot) :
    (wing f x.body.box).seq (x.reel d).inv =
      (x.reel c).inv.seq (x.kick (steady f)) := by
  rw [← MX.id_seq ((wing _ _).seq _), ← Rib.inv_hom (x.reel c), MX.assoc,
    ← MX.assoc (x.reel c).hom, turn_square, MX.assoc, Rib.hom_inv, MX.seq_id]

theorem ramp_square (h : f.Uses B.edict.st.U B.outer) (u : X.Edge x y) :
    (((ramp X c).move u).seq (wing f y.body.box)).Same B.edict.st.U
      ((wing f x.body.box).seq ((ramp X d).move u)) := by
  have z : (steady f).Uses B.edict.st.U B.outer := h.mono fun _ w _ => w
  have q := u.kick_square s.setup s.ruler z
  change MX.Same _
    ((((x.reel c).inv.seq (u.atBatch _)).seq (y.reel c).hom).seq (wing f y.body.box))
    ((wing f x.body.box).seq (((x.reel d).inv.seq (u.atBatch _)).seq (y.reel d).hom))
  rw [MX.assoc, turn_square, ← MX.assoc (wing _ _), ← MX.assoc (wing _ _),
    unturn_square, ← MX.assoc _ (y.kick _) _, MX.assoc (x.reel _).inv,
    MX.assoc (x.reel _).inv (x.kick _)]
  exact ((MX.Same.refl _).seq q.symm).seq (MX.Same.refl _)

end Tower
/-! ## Turning the corner -/

variable [Serre.Available.{0}]

section
variable {p q : Sheet M.N D} {e : Edict M D ι} {r : Reader M D}

theorem Base.elevator_rib (s : Base o e r)
    (d : Rib p.box q.box) (clear : d.Guarded e.guard e.st.U)
    (hp : Val e p) (hq : Val e q)
    (h : ∀ k, (o.airMap e.st d.hom).push (o.airRoom e.st p k) = o.airRoom e.st q k) :
    Elevator o e r p q d.hom := by
  let i := o.ribAir e.st d
  have z : Hoist o e.st p q d.hom := ⟨i.hom_isIso,h⟩
  have z' : Hoist o e.st q p d.inv := by
    refine ⟨i.inv_isIso,fun k => ?_⟩
    rw [← h k]
    change i.inv.push (i.hom.push _) = _
    rw [← Mor.seq_push, i.hom_inv, Mor.aid_push]
  have c := z.ticket s.laws hp hq (clear.hom s.guard)
  have c' := z'.ticket s.laws hq hp (clear.inv s.guard)
  refine ⟨z,c,⟨r.map q p d.inv,?_,?_⟩⟩
  · rw [← s.seq c c', d.hom_inv, s.id hp]
  · rw [← s.seq c' c, d.inv_hom, s.id hq]

end

theorem Tower.turn (s : Tower o X) {r} (ha : X.placed a r)
    (swarm : ∀ {x : X.Dot}, x.Live → Swarm B.edict.st x.body.tag.width (x.endBatch a.batch))
    (weaves : ∀ {z : Entry I D}, B.edict.head.Live z → ∀ k,
      (o.duo.cut z.yaw k).Weaves B.edict.st z.width) :
    Apron.Taxi o (gate X a) (ramp X a.batch) := by
  refine Apron.taxi s.toBase (s.allows_gate a) (s.allows_ramp a.batch)
    (fun x => (x.reel a.batch).hom) (fun u => gate_square a u) ?_
  intro x hx
  have g : X.Good a := s.toTaut.good ha
  refine s.toBase.elevator_rib (p := x.plate a) (q := x.endCell a.batch) (x.reel a.batch)
    (s.reel _ _) (g hx) ⟨swarm hx,hx⟩ (fun k => ?_)
  rw [← x.shadow_stamp o s.laws.rules hx k g (swarm hx) (weaves hx k)]
  exact x.push_shadow o a.batch k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
