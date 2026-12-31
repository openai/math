module

public import OAI.NumberTheory.Langlands.UltraBasic

/-! # Ultraproducts of gates defined almost everywhere -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Lab.Gate

open Filter

variable {I : Type} {F : LabelFamily I}
  (A B : Lab F.kit) (g : ∀ i, Map (A.seq i) (B.seq i))
  (h : ∀ᶠ i in F.U.f, Function.Bijective (g i))

/-- Ultraproduct gate from representative maps. -/
def ultraMap (h : ∀ᶠ i in F.U.f, Function.Bijective (g i)) : Gate A B :=
  ⟨Equiv.ofBijective (Map.ultra A B g)
    ((Map.reps_ultra A B g).bijective_iff.mpr h), (Map.ultra _ _ _).isMap⟩

theorem reps_ultraMap : A.Reps B (ultraMap A B g h) (fun i => g i) :=
  Map.reps_ultra A B g

end OAI.NumberTheory.Langlands.Lab.Gate
