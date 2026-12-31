module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Viable
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

/-! # Silent song at a fixed string -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
open FieldSetup Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}

abbrev desk (a : S.QuakeShape) : (Marks.left a).Side :=
  ⟨false,Finset.mem_singleton_self _⟩

lemma desk_eq {a : S.QuakeShape} (s : (Marks.left a).Side) :
    s = desk a := Subtype.ext (Finset.mem_singleton.mp s.prop)

def Hush (q : l.Quake) (x : q.String false) (b D : ℕ) : Prop :=
  ∃ sig : (Marks.left q.shape).Song b, (∀ i, (sig i).Terminal) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ P : l.Plate q.shape false,
      (∀ i, Coset.Close (Fr.ideal p t) (Coset.mk (AinfC p) (P.vertex i)) (x.lat i)) →
      (∀ i, Coset.Close (Fr.ideal p t) (Coset.mk (AinfC p) (fun _ : Unit => P.aux i)) (x.aux i)) →
      (Marks.left q.shape).Receives D (desk _) P t sig 0

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
