module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Faint

/-!
# Level daylight

Level along shifted germs, or in the strongest case uniform over all roots
(in each fixed scope/shape).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Daylight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Level (D : Daylight S) : Prop :=
  ∀ {p} (l : S.Scope p) {a} (x y : l.RootDay a) (j : l.J) {t : ℝ}, 0 < t →
    Tags.String.Synch t (l.dayShift j x) y → ∀ s, D.rate l x s = D.rate l y s

def Uniform (D : Daylight S) : Prop :=
  ∀ {p} (l : S.Scope p) {a} (x y : l.RootDay a) s, D.rate l x s = D.rate l y s

lemma Uniform.level {D : Daylight S} (u : D.Uniform) : D.Level :=
  by intro _ l _ x y _ _ _ _; exact u l x y

end OAI.NumberTheory.Langlands.LatticeModifications.Daylight
