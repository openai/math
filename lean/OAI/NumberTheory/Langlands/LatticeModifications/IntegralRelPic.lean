module

public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic

/-!
# Relative Witt determinant (no rationalization)

Specified on perfect-local groupoids and bounded pairs. Only asks
for classes of equivariant lines (no coherent isomorphisms).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG GhostSystem.Lat CategoryTheory

structure IntegralRelPic (p : ℕ) [Fact p.Prime] (k : Type)
    [CommRing k] [ZeroCast k p] [PerfectRing k p] where
  get {X : Space k} {G : GD X} {n} {s : GhostSystem p G n} :
    s.Lat → s.Lat → EPic G
  down {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M : s.Lat} {r} (h : L.Down r M) :
    get L M = ((L.quot M h.le).det h.hasRank).cls
  add {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M N : s.Lat} (h : L.Near M) (k : M.Near N) :
    get L M + get M N = get L N
  pull {X Y : Space k} {G : GD X} {H : GD Y}
      {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      [PerfectLocal p Y] [PerfectLocal p H.arr]
      {L M : s.Lat} (h : L.Near M) {f : Y ⟶ X} (u : H.Map G f) :
    EPic.pull u (get L M) = get (L.pull u) (M.pull u)

class IntegralRelPicAPI (p : ℕ) [Fact p.Prime] (k : Type)
    [CommRing k] [ZeroCast k p] [PerfectRing k p] : Prop where
  nonempty : Nonempty (IntegralRelPic p k)
  resolve {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M : s.Lat} (h : L.Near M)
      {a b : EPic G}
      (H : ∀ {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
        {f : Y ⟶ X} (u : H.Map G f), UnitWalk (L.pull u) (M.pull u) →
        EPic.pull u a = EPic.pull u b) : a = b

end OAI.NumberTheory.Langlands.LatticeModifications
