module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PadOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Manifest

/-! Sliding the static payload along a tour -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable (a : Tube l H M) (d : Bool)
variable {p q : Batch M.N} {v w : Grain M.N}

abbrev Road (p q : Batch M.N) := Tour (Tape M) p q

def crossTour (v : Grain M.N) : Transport T M (Tape M) where
  obj p := a.surface d p v
  edge f t := static d f (a.fare v t)

def tollTour (v : Grain M.N) : Hop M (Tape M) where
  obj p := load p v
  edge f := toll f v

variable {a}

/-- Slide permit. -/
structure Slide (m : a.Manifest) (s : Road p q) (v : Grain M.N) : Prop where
  pad : s.Nodes fun p => a.Pad d p v
  admits : s.All fun f => a.Admits (toll f v)
  allows : m.Covers s (a.crossTour d v)

namespace Slide
variable {d} {m : a.Manifest} {s : Road p q} (h : a.Slide d m s v)

include h

theorem valid : s.Valid (a.trip (a.crossTour d v)) :=
  m.valid s _ h.allows

theorem toll_valid : s.Valid (a.mount (tollTour v)) :=
  (h.pad.and h.valid).mono fun f ⟨⟨x,y⟩,k⟩ => (x.across y f).iff_iso.mpr k

def bill : a.rate (load p v) ≅ a.rate (load q v) := s.eval _ h.toll_valid

def deck : a.pool d p v ≅ a.pool d q v := s.eval _ h.valid

theorem raft : a.Raft h.bill := Tube.raft s _ h.toll_valid h.admits

theorem path : m.Path h.deck := m.path s _ h.allows

theorem feed : Carry h.bill h.deck (a.feed d p v) (a.feed d q v) :=
  s.carry _ _ h.toll_valid h.valid (fun p => a.feed d p v)
    (h.pad.mono fun f k => (k.1.across k.2 f).hom.symm)

theorem along {n : a.Manifest} (k : a.Slide d n s w)
    {R S : Region M} (su : s.All fun f => f.Uses a.U R)
    {g : Shoot M v w} (gu : g.tape.Uses a.U S) (r : Apart a.U R S) :
    Carry h.deck k.deck (a.along d p g) (a.along d q g) :=
  s.carry _ _ h.valid k.valid (fun p => a.along d p g)
    ((su.and (h.pad.and k.pad)).mono fun _ l =>
      (a.interchange d l.1 gu r l.2.1.2.surface l.2.2.1.surface).symm)

omit h
theorem across {X : Type} {E : X → X → Type} {x y : X} {s : Tour E x y}
    {n : a.Manifest} (i j : Tour.View E (Tape M))
    (h : a.Slide d m (s.map i) v) (k : a.Slide d n (s.map j) v)
    (f : ∀ x, Tape M (i.obj x) (j.obj x))
    (sq : s.All fun {x y} e => ((f x).seq (j.edge e)).Same a.U ((i.edge e).seq (f y))) :
    Carry h.deck k.deck (a.across d (f x) v) (a.across d (f y) v) := by
  refine s.carry_map i j _ _ h.valid k.valid (fun x => a.across d (f x) v) ?_
  have r := ((s.all_map ..).mp h.pad).and ((s.all_map ..).mp k.pad)
  apply (r.and sq).mono
  intro x y e l
  refine a.send_square l.1.2.1.surface l.1.1.2.surface ?_
  exact Eventually.of_forall fun t => by
    simp only [crossTour]
    rw [← static_seq, ← static_seq]
    exact static_same d l.2 _

