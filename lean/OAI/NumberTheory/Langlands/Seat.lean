module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk.Thread

/-!
# Changing seats

Re-rooting a square over a new ambient object, related by an epimorphism.
In an air: if the old and new ambient agree exactly on almost every year,
we can re-root canonically. Annual rim presentations and squares over
annual operators have easy criteria by AE agreement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section
variable {C : Ac} {X Y Z X' Y' Z' : C}

/-- The identity at equal objects and zero otherwise. -/
def ifSame (X Y : C) : Mor X Y := by
  classical
  exact if h : X = Y then h ▸ aid X else 0

@[simp] theorem ifSame_self (X : C) : ifSame X X = aid X := by simp [ifSame]

namespace Sq
variable [Abel C] {f : Mor X Y} {g : Mor X' Y'}

/-- Re-seat the ratio via an epimorphism from another ambient object. -/
def reseat (q : Sq Y Z) (h : f.Epic) : Sq X Z :=
  (epi f h).seq q

theorem reseat_rim (q : Sq Y Z) (h : f.Epic) (b) :
    (q.reseat h).rim b = f.pull (q.rim b) := by
  rw [reseat, rim_seq, epi_pull]

theorem Square.reseat {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}
    {q : Sq Y Z} {r : Sq Y' Z'} (k : q.Square r b c) {hf : f.Epic} {hg : g.Epic}
    (e : a ≫ₐ g = f ≫ₐ b) :
    (q.reseat hf).Square (r.reseat hg) a c := by
  apply Square.horiz _ k
  intro x y h
  rw [epi_has] at h ⊢
  rw [← h, ← Mor.seq_apply, e, Mor.seq_apply]

end Sq
end

namespace LatticeModifications.Bulk

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (m : Bulk U C) [Serre.Available.{0}]
  {X Y X' Y' : ∀ i, C i}
  {Z Z' : m.plan.cat}

theorem thread_same_seq (h : ∀ᶠ i in U.f, X i = Y i) :
    (m.thread fun i => ifSame (X i) (Y i)) ≫ₐ
      (m.thread fun i => ifSame (Y i) (X i)) = aid _ := by
  rw [m.thread_seq]
  refine (m.thread_ae ?_).trans (m.plan.map_aid (m.obj X))
  filter_upwards [h] with i e
  change ifSame (X i) (Y i) ≫ₐ ifSame (Y i) (X i) = aid (X i)
  rw [e]; simp

/-- Canonical isomorphism between seats agreeing on almost every year. -/
def seatIso (h : ∀ᶠ i in U.f, X i = Y i) : IsoA (m.obj X) (m.obj Y) where
  hom := m.thread fun i => ifSame (X i) (Y i)
  inv := m.thread fun i => ifSame (Y i) (X i)
  hom_inv := m.thread_same_seq h
  inv_hom := m.thread_same_seq (h.mono fun _ => Eq.symm)

def seat (h : ∀ᶠ i in U.f, X i = Y i) (q : Sq (m.obj Y) Z) :
    Sq (m.obj X) Z :=
  q.reseat (m.seatIso h).hom_epic

theorem seat_rim {h : ∀ᶠ i in U.f, X i = Y i}
    {q : Sq (m.obj Y) Z} {b}
    {s : ∀ i, Sb (X i)} {t : ∀ i, Sb (Y i)}
    (r : q.rim b = m.shard t)
    (e : ∀ᶠ i in U.f, (ifSame (X i) (Y i)).pull (t i) = s i) :
    (m.seat h q).rim b = m.shard s := by
  rw [seat, Sq.reseat_rim, r, ← m.shard_ae e]
  exact (m.plan.sub_pull _ _ _ _).symm

theorem seat_square {h : ∀ᶠ i in U.f, X i = Y i}
    {h' : ∀ᶠ i in U.f, X' i = Y' i}
    {q : Sq (m.obj Y) Z} {r : Sq (m.obj Y') Z'}
    {f : ∀ i, Mor (X i) (X' i)} {g : ∀ i, Mor (Y i) (Y' i)}
    {c : Mor Z Z'} (k : q.Square r (m.thread g) c)
    (e : ∀ᶠ i in U.f,
      f i ≫ₐ ifSame (X' i) (Y' i) = ifSame (X i) (Y i) ≫ₐ g i) :
    (m.seat h q).Square (m.seat h' r) (m.thread f) c := by
  apply k.reseat
  simpa only [seatIso, thread_seq] using m.thread_ae e

end LatticeModifications.Bulk
end OAI.NumberTheory.Langlands
