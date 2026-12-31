module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Mark
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Comparison of jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith} {P : S.Paint R} {P' : S'.Paint R'}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ}

variable {K : Card P t p m} {K' : Card P' t p m}
  {f : AF R.C R'.C} {h : AF K.U.C K'.U.C}
  {g : AF (Prolongation K.s.H) (Prolongation K'.s.H)}

/-- Unpack and read, without changing seats yet. -/
def label (K : Card P t p m) (X) :=
  (K.unpack X).hom ≫ₐ (K.good.read K.pos _).hom

theorem meet_label (K : Card P t p m) (X) :
    (K.meet X).hom =
      K.label X ≫ₐ K.drop.app _ ≫ₐ (K.reduced m).map (K.seatIso.app X).hom := by
  erw [meet_hom, mark_hom, label, Mor.seq_assoc, Mor.seq_assoc]

/-- Sufficient criterion for a bridge. Suppose we have a square χ
between old and fresh geometry. Upstairs on fresh geometry, suppose
we can transport reduction via h and plain sections via g.

Then we can transport both jets and evaluation; to check what this
does on wires, it suffices to check how we transport the plain
sections at width m. -/
theorem square
    (χ : AI (K.F.c.seq h) (f.seq K'.F.c))
    (r : ∃ ρ : AI ((reduce K.u).seq h) (h.seq (reduce K'.u)),
      ∀ A, h.map ((red K.u).app A) ≫ₐ (ρ.app A).hom = (red K'.u).app (h A))
    (η : ∀ w, AI ((K.c.H0 w).seq g) (h.seq (K'.c.H0 w)))
    (d : ∀ A, g.map ((K.c.rad0 p 0 m).app A) ≫ₐ ((η m).app A).hom =
      ((η 0).app A).hom ≫ₐ (K'.c.rad0 p 0 m).app (h A)) :
    ∃ b : K.drum.Bridge K'.drum f g, ∀ {X Y : C}
      (v : IsoA (f (wb P X)) (wb P' Y))
      (a : Mor (h (K.s.i (K.s.wire X))) (K'.s.i (K'.s.wire Y))) z,
      h.map (K.seatIso.app X).hom ≫ₐ (χ.app _).hom ≫ₐ K'.F.c.map v.hom =
        a ≫ₐ (K'.seatIso.app Y).hom →
      g.map (K.label X) ≫ₐ ((η m).app _).hom ≫ₐ (K'.c.H0 m).map a =
        z ≫ₐ K'.label Y →
      g.map (K.meet X).hom ≫ₐ (b.high.app _).hom ≫ₐ (K'.j m).map v.hom =
        z ≫ₐ (K'.meet Y).hom := by
  obtain ⟨ρ,r⟩ := r
  let k : AI ((K.reduced m).seq g) (h.seq (K'.reduced m)) :=
    ((η m).pre _).trans (ρ.post (K'.c.H0 m))
  have e (A) :
      g.map (K.drop.app A) ≫ₐ (k.app A).hom =
        ((η m).app A).hom ≫ₐ K'.drop.app (h A) := by
    change _ ≫ₐ ((η m).app _).hom ≫ₐ (K'.c.H0 m).map _ = _
    erw [raₐ% (η m).natural ((red K.u).app A)]
    dsimp only [AF.seq_map]
    rw [← AF.map_seq, r]
    rfl
  refine ⟨⟨((η 0).pre _).trans (χ.post (K'.c.H0 0)), (k.pre _).trans (χ.post (K'.reduced m)), ?_⟩, ?_⟩
  · intro A
    change g.map ((K.c.rad0 p 0 m).app _ ≫ₐ K.drop.app _) ≫ₐ
      (k.app _).hom ≫ₐ (K'.reduced m).map (χ.app _).hom =
      (((η 0).app _).hom ≫ₐ (K'.c.H0 0).map _) ≫ₐ (K'.c.rad0 p 0 m).app _ ≫ₐ K'.drop.app _
    rw [raₐ% g.map_seq, raₐ% e, raₐ% d, ← AT.natural, ← raₐ% AT.natural, Mor.seq_assoc]
  · intro X Y v a z s t
    rw [meet_label, meet_label]
    change _ ≫ₐ ((k.app _).hom ≫ₐ (K'.reduced m).map _) ≫ₐ (K'.reduced m).map _ = _
    rw [Mor.seq_assoc, raₐ% g.map_seq, raₐ% g.map_seq]
    erw [raₐ% k.natural (K.seatIso.app X).hom]
    rw [AF.seq_map h]
    erw [raₐ% e, ← (K'.reduced m).map_seq, ← (K'.reduced m).map_seq, s,
      (K'.reduced m).map_seq, ← raₐ% AT.natural, raₐ% t]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
