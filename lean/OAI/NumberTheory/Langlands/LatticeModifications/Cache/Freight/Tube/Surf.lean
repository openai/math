module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PadOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Manifest

/-! Moving the dynamic grain along a tour (vacuum) -/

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

def alongTour (p : Batch M.N) : Transport T M (Shoot M) where
  obj v := a.surface d p v
  edge g t := dyn d p (a.tap g t)

def haulTour (p : Batch M.N) : Hop M (Shoot M) where
  obj v := load p v
  edge g := haul p g

variable {a}

structure Surf (m : a.Manifest) (p : Batch M.N) (s : Tour (Shoot M) v w) : Prop where
  pad : s.Nodes fun v => a.Pad d p v
  admits : s.All fun g => a.Admits (haul p g)
  allows : m.Covers s (a.alongTour d p)

namespace Surf
variable {d} {m : a.Manifest} {s : Tour (Shoot M) v w} (h : a.Surf d m p s)
include h

theorem valid : s.Valid (a.trip (a.alongTour d p)) :=
  m.valid s _ h.allows

theorem haul_valid : s.Valid (a.mount (haulTour p)) :=
  (h.pad.and h.valid).mono fun g ⟨⟨x,y⟩,k⟩ => (x.along y g).iff_iso.mpr k

def bill : a.rate (load p v) ≅ a.rate (load p w) := s.eval _ h.haul_valid

def deck : a.pool d p v ≅ a.pool d p w := s.eval _ h.valid

theorem raft : a.Raft h.bill := Tube.raft s _ h.haul_valid h.admits

theorem path : m.Path h.deck := m.path s _ h.allows

theorem feed : Carry h.bill h.deck (a.feed d p v) (a.feed d p w) :=
  s.carry _ _ h.haul_valid h.valid (fun v => a.feed d p v)
    (h.pad.mono fun g k => (k.1.along k.2 g).hom.symm)

theorem across {n : a.Manifest} (k : a.Surf d n q s)
    {R S : Region M} (su : s.All fun g => g.tape.Uses a.U S)
    {f : Tape M p q} (fu : f.Uses a.U R) (r : Apart a.U R S) :
    Carry h.deck k.deck (a.across d f v) (a.across d f w) :=
  s.carry _ _ h.valid k.valid (fun v => a.across d f v)
    ((su.and (h.pad.and k.pad)).mono fun _ l =>
      a.interchange d fu l.1 r l.2.2.1.surface l.2.1.2.surface)

