module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
Window motion at offset one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def Slide (q : l.Quake) (x y : q.Pair) : Prop :=
  ∃ j v, y = x.window (1,j,v)

lemma Slide.refl {q : l.Quake} (x : q.Pair) : Slide q x x := by
  let := l.action
  have h₁ : l.geometry.shift x.label 1 = x.label := by
    change (Offset.adel 1)⁻¹ • x.label = _
    rw [map_one,inv_one,one_smul]
  have h₂ : l.geometry.blur x.label 1 = x.label := by
    change ((1 : MGL.awayK S.n F p S.b).val)⁻¹ • x.label = _
    simp
  refine ⟨1,1,?_⟩
  symm
  apply FieldSetup.Scope.Quake.Pair.ext
  · funext s
    change q.shift (1 : l.J)⁻¹ (x.string s) = _
    rw [inv_one,q.shift_one]
  · change l.geometry.blur (MulOpposite.op (1 : l.J) • l.geometry.shift x.label 1) 1 = _
    rw [h₁,MulOpposite.op_one,one_smul,h₂]

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
