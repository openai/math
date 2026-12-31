module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Slots by comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- A display link between two objects. -/
def Fellow {C D : TriCat.{0}} (P : Price C) (Q : Price D) (a : C) (b : D) : Prop :=
  ∃ F : C ⥤ D, P.Display Q F ∧ Nonempty (F.obj a ≅ b)

namespace Fellow

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {a : C} {b : D} {p : ℝ}

lemma self {F : C ⥤ D} (d : P.Display Q F) (a : C) : Fellow P Q a (F.obj a) :=
  ⟨F,d,⟨Iso.refl _⟩⟩

lemma mass (h : Fellow P Q a b) :
    Q.mass b = P.mass a := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [Q.mass_iso i.symm, d.mass]

lemma r (h : Fellow P Q a b) (p : ℝ) :
    Q.r p b = P.r p a := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [Q.r_iso p i.symm, d.r]

lemma lower (h : Fellow P Q a b) (p : ℝ) :
    Q.mass (Q.lower p b) = P.mass (P.lower p a) := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [Q.mass_iso (Q.lower_iso _ i.symm).some,
    Q.mass_iso (d.lower p a).some, d.mass]

lemma upper (h : Fellow P Q a b) (p : ℝ) :
    Q.mass (Q.upper p b) = P.mass (P.upper p a) := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [Q.mass_iso (Q.upper_iso _ i.symm).some,
    Q.mass_iso (d.upper p a).some, d.mass]

lemma high (h : Fellow P Q a b) :
    Q.High p b ↔ P.High p a := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [← d.high_iff]
  exact ⟨fun l => Q.high_iso l i.symm, fun l => Q.high_iso l i⟩

lemma low (h : Fellow P Q a b) :
    Q.Low p b ↔ P.Low p a := by
  obtain ⟨F,d,⟨i⟩⟩ := h
  rw [← d.low_iff]
  exact ⟨fun l => Q.low_iso l i.symm, fun l => Q.low_iso l i⟩

lemma ge (h : Fellow P Q a b) :
    Q.Ge p b ↔ P.Ge p a :=
  ⟨fun k _ l => h.high.mp (k l), fun k _ l => h.high.mpr (k l)⟩

end Fellow

variable {X Y : RatSlot} {F : X.Act ⥤ Y.Act} {d : ℕ} {b : Book}


lemma Book.Allows.fellow (bud : b.Allows d Y)
    (ex : ∀ t, TriCat.Exact (X.Γ t))
    (disp : ∀ z, (X.P z).Display (Y.P z) F)
    (taps : ∀ t a, Fellow X.Q Y.Q ((X.Γ t).obj a) ((Y.Γ t).obj (F.obj a))) :
    b.Allows d X where
  budget := {
    exact := ex
    eval_ge := fun {z _ _} t h =>
      (taps t _).ge.mp (bud.budget.eval_ge t ((disp z).ge_iff.mpr h))
    eval_low := fun {z _ _} t h =>
      (taps t _).low.mp (bud.budget.eval_low t ((disp z).low h))
    eval_cost := fun z t => by
      obtain ⟨c,p,b⟩ := bud.budget.eval_cost z t
      exact ⟨c,p,fun a => by
        rw [← (taps t a).mass, ← (disp z).mass]
        exact b _⟩
    recover_lower := fun z x _ _ hr hl => by
      obtain ⟨s,hs,f⟩ := bud.budget.recover_lower z x hr hl
      refine ⟨s,hs,fun v p {_} h l => ?_⟩
      rw [← (Fellow.self (disp z) v).lower]
      exact f _ _ h fun t ht => ((taps t v).lower p).le.trans (l _ ht)
    recover_upper := fun z x _ _ hr hl => by
      obtain ⟨s,hs,f⟩ := bud.budget.recover_upper z x hr hl
      refine ⟨s,hs,fun v p {_} h l => ?_⟩
      rw [← (Fellow.self (disp z) v).upper]
      exact f _ _ h fun t ht => ((taps t v).upper p).le.trans (l _ ht)

    eval := fun z {t} _ h a => by
      rw [← (taps t a).mass, ← (disp z).mass]
      exact bud.budget.eval z h _
    move := fun z y a => by
      rw [← (disp y).mass, ← (disp z).mass]
      exact bud.budget.move z y _
  }
  bpf := {
    pos := bud.bpf.pos
    propagate := by
      intro a v k l t u _ f _ tri h i j m n s
      rw [← (taps t k).r] at s
      rw [← (taps u k).r]
      refine bud.bpf.propagate (tri.map (disp I).exact) h i j ?_ ?_ s
      · exact fun x h j => (taps x a).high.mpr (m _ h j)
      · exact fun x h j => ((taps x v).lower f).le.trans (n _ h j)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
