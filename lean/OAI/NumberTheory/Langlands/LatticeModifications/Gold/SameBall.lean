module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linked

/-! # Ball at ordinary depth (same label) -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

def SameBall (q : l.Quake) (x y : q.Pair) (h : ℝ) : Prop :=
  x.label = y.label ∧
    Tags.String.Box (Tags.depth p _) (fun _ => h) (x.string false) (y.string false)

lemma SameBall.mono {q : l.Quake} {x y : q.Pair} {h h' : ℝ}
    (s : SameBall q x y h) (le : h' ≤ h) :
    SameBall q x y h' :=
  ⟨s.1,s.2.mono (fun _ _ e => Witt.Frame.ideal_anti <|
    div_le_div_of_nonneg_right e
      (Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)).le) (fun _ => le)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
