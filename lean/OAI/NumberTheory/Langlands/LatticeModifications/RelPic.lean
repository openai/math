module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle
public import OAI.NumberTheory.Langlands.AG.EPic.EPicRat
public import OAI.NumberTheory.Langlands.AG.EQC.Exterior

/-!
# Relative Witt determinant

We work only up to rational Picard class. `L.relPic M` is oriented
as `det(L/M)` when M ≤ L. `RelPicAPI` is the interface; in particular
a resolution principle: Picard identities may be checked where two
given lattices are connected by an equivariant zigzag of unit steps.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
variable {X Y : Space k} {G : GD X} {H : GD Y} {n : ℕ} {s : GhostSystem p G n}

namespace GhostSystem.Lat

/-- Connectivity via unit steps. -/
inductive UnitWalk : s.Lat → s.Lat → Prop
  | down {L M} (h : Down 1 L M) : UnitWalk L M
  | refl (L) : UnitWalk L L
  | symm {L M} : UnitWalk L M → UnitWalk M L
  | trans {L M N} : UnitWalk L M → UnitWalk M N → UnitWalk L N

lemma UnitWalk.near {L M : s.Lat} (h : UnitWalk L M) : L.Near M := by
  induction h with
  | down h => exact h.near
  | refl L => exact .refl L
  | symm _ ih => exact ih.symm
  | trans _ _ h h' => exact h.trans h'

lemma UnitWalk.pull {L M : s.Lat} (h : UnitWalk L M) {f : Y ⟶ X} (u : H.Map G f) :
    UnitWalk (L.pull u) (M.pull u) := by
  induction h with
  | down h => exact .down (h.pull u)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h h' => exact h.trans h'

end GhostSystem.Lat

open GhostSystem.Lat

structure RelPicData (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] where
  get {X : Space k} {G : GD X} {n : ℕ} {s : GhostSystem p G n} :
    s.Lat → s.Lat → ℚ ⊗[ℤ] EPic G

structure RelPicData.Laws (D : RelPicData p k) : Prop where
  down [PerfectRing k p] {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M : s.Lat} {r} (h : L.Down r M) :
    D.get L M = (1 : ℚ) ⊗ₜ[ℤ] ((L.quot M h.le).det h.hasRank).cls
  add [PerfectRing k p] {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M N : s.Lat} (h : L.Near M) (k : M.Near N) :
    D.get L M + D.get M N = D.get L N
  pull [PerfectRing k p] {X Y : Space k} {G : GD X} {H : GD Y}
      {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      [PerfectLocal p Y] [PerfectLocal p H.arr]
      {L M : s.Lat} (h : L.Near M) {f : Y ⟶ X} (u : H.Map G f) :
    EPic.pullQ u (D.get L M) = D.get (L.pull u) (M.pull u)

class RelPicAPI (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] : Prop where
  exists_laws : ∃ D : RelPicData p k, D.Laws
  resolve [PerfectRing k p] {X : Space k} {G : GD X} {n} {s : GhostSystem p G n}
      [PerfectLocal p X] [PerfectLocal p G.arr]
      {L M : s.Lat} (h : L.Near M)
      {a b : ℚ ⊗[ℤ] EPic G}
      (H : ∀ {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
        {f : Y ⟶ X} (u : H.Map G f), UnitWalk (L.pull u) (M.pull u) →
        EPic.pullQ u a = EPic.pullQ u b) : a = b

open Classical in
def RelPicData.standard (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] :
    RelPicData p k :=
  if h : ∃ D : RelPicData p k, D.Laws then h.choose else ⟨fun _ _ => 0⟩

lemma RelPicData.standard_laws [h : RelPicAPI p k] : (standard p k).Laws := by
  rw [standard,dite_eq_left h.exists_laws]
  exact h.exists_laws.choose_spec

namespace GhostSystem.Lat

/-- Determinant of L relative to M. Only specified for uniformly nearby lattices. -/
def relPic (L M : s.Lat) : ℚ ⊗[ℤ] EPic G :=
  (RelPicData.standard p k).get L M

variable [RelPicAPI p k] [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
variable {L M N : s.Lat}

lemma Down.relPic {r} (h : L.Down r M) :
    L.relPic M = (1 : ℚ) ⊗ₜ[ℤ] ((L.quot M h.le).det h.hasRank).cls :=
  RelPicData.standard_laws.down h

lemma Near.relPic_add (h : L.Near M) (h' : M.Near N) :
    L.relPic M + M.relPic N = L.relPic N :=
  RelPicData.standard_laws.add h h'

lemma Near.pull_relPic (h : L.Near M) [PerfectLocal p Y] [PerfectLocal p H.arr]
    {f : Y ⟶ X} (u : H.Map G f) :
    EPic.pullQ u (L.relPic M) = (L.pull u).relPic (M.pull u) :=
  RelPicData.standard_laws.pull h u

lemma relPic_self (L : s.Lat) : L.relPic L = 0 := by
  simpa using (Near.refl L).relPic_add (.refl _)

lemma Near.relPic_neg (h : L.Near M) : - L.relPic M = M.relPic L :=
  neg_eq_of_add_eq_zero_right ((h.relPic_add h.symm).trans (relPic_self _))

end GhostSystem.Lat
end OAI.NumberTheory.Langlands.LatticeModifications
