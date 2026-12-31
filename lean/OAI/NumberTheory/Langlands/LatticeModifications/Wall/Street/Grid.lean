module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Door
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Resolving all residues on a sufficiently high screen
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {D : Setting R} {O P : Layer S} {r : Reading D O} {s : Reading D P}
 {i : R.I} {aim : D.Stone → R.JAll} {k : ℕ∞}

/-- Enough resolution to activate *every* white carrier, i.e. locus admitting
a basic return in the standard frame at every special point. -/
def Wired (i : R.I) (r : Reading D O) (aim : D.Stone → R.JAll) (k : ℕ∞) : Prop :=
  ∀ ⦃X : Space R.k⦄, Charted X → ∀ p : X ⟶ O.sp, Lit r p →
    ∃ g : X ⟶ Door R k, Echo i r aim p g

/-- Arbitrarily high gauge precision at sufficiently high level. -/
def Power (A : Ordnance S) (i : R.I) (aim : A.D.Stone → R.JAll) : Prop :=
  ∀ k n : ℕ, ∃ X : A.Rig, n ≤ X.O.level ∧ Wired i X.r aim k

section
variable {X : Space R.k} {p : X ⟶ P.sp} {a : P.Map O}

lemma Lit.comp_reads (h : Lit s p) (e : a.Reads s r) : Lit r (p ≫ a.sp) := by
  intro x
  obtain ⟨b,d,w,hp⟩ := h x
  exact ⟨b,d,w, (e _ _).symm.trans (congrArg _ hp)⟩

lemma Echo.of_reads {g : X ⟶ Door R k} (h : Echo i r aim (p ≫ a.sp) g) (e : a.Reads s r) :
    Echo i s aim p g := fun x b d w hp => h x b d w ((e _ _).symm.trans (congrArg _ hp))

end

lemma Wired.up (h : Wired i r aim k) {a : P.Map O} (e : a.Reads s r) : Wired i s aim k := by
  intro X hx p lit
  obtain ⟨g,hg⟩ := h hx _ (lit.comp_reads e)
  exact ⟨g,hg.of_reads e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
