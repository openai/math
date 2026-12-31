module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sailing
public import OAI.CategoryTheory.Langlands.CatRat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube


/-!
# PIT: digest of the course argument

Crew criterion for a good tester, and operating readers (including
the voyage criterion) on the resulting tester.
-/

section
variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable (e : Edict M D ι)

/-- High vanishing to relief slabs at a label gap. Arrow formulated
as the identity matrix with the target retagged. -/
def WindSafe (d : D) (z : ι → ℚ) :=
  ∀ s p : e.Packet, e.program.test.label p - e.program.test.label s = z →
    ∀ h : e.program.ok (p.val.tilt (-d)),
    let f := e.program.test.gen.map (e.program.arrow p ⟨_,h⟩ (.id M p.val.box))
    ∀ {c : e.program.test.T.Obj} {g}, e.program.test.T.triCat.tri f (g : _ ⟶ c) →
      ∀ i : ℤ, 0 < i →
        Subsingleton ((e.program.test.T.hom (e.program.test.gen.obj s) c).H i)

end

class Theorem : Prop where
  good {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {a : Crew M D} {f} :
    a.Sound e f → e.program.test.Good
  verified {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {x : Context M D} {r : Reader M D} :
    e.Basic → e.Rise → (v : r.Verified e) → (g : x.Global e) →
      (Reader.page (v.global g)).Valid
  voyage {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {a : Crew M D} {h : Heading D ι}
    {x : Context M D} {r : Reader M D} :
    a.Sound e True → (v : r.Sailing e h x.stamp) → (g : x.Global e) →
      (Reader.page (v.global g)).Valid
  cruise {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {a : Crew M D} {h : Heading D ι}
    {t : Stamp M} {r : Reader M D} :
    a.Sound e True → r.Sailing e h t → r.Cruise e h t
  cure {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {a : Crew M D} {f} {d z} :
    a.Sound e f → a.Cure e d z → WindSafe e d z
  pioneer {I D ι : Type} {M : Machine I} [AddCommGroup D] {e : Edict M D ι}
    (b : e.Basic) (t : e.Turns True) (p q : e.Packet)
    (l : e.program.test.label p = e.program.test.label q)
    (r : e.program.test.rank p = e.program.test.rank q) :
    Relation.EqvGen (fun p q : e.Packet =>
      e.program.test.label p = e.program.test.label q ∧
      e.program.test.rank p = e.program.test.rank q ∧
      ∃ f : p ⟶ q, IsIso (e.program.test.gen.map f)) p q

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
