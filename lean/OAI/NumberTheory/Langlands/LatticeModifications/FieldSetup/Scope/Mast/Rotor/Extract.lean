module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regatta
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunt

/-!
# Uniform extraction law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Mast} {z : S.Timbre p} {c : ℕ}

def Pumps {q : l.Quake} (o : a.Rotor z q c) (B : ℕ) (r : ℝ) : Prop :=
  ∀ s, Shunt (q := a.cue z) (s := a.side) (q' := q) (s' := s)
    (fun d : a.Seat z => d.2) (fun d => o.ride s d.2) B r

def Extraction (l : S.Scope p) : Prop :=
  ∀ {Z} (w : Arrays S Z) (B : ℕ) (r : ℝ), ∃ P₀ > 0, ∀ P ≥ P₀, ∃ C K : ℝ, 0 ≤ C ∧
    ∀ {y} (v : Venue l y) {k : Z} (solo : ∀ i, i = k) {a : l.Mast} {z c}
      (o : a.Rotor z (v.quake k) c), o.Pumps B r →
      ∀ t {rain allowed H ε n n₀ N}, t + c ≤ n₀ → max B t ≤ N →
        Forecast v Z rain allowed w H P ε N →
        ∀ b, ClimateAt rain allowed ε n n₀ b →
          ∃ u : a.U z, Tests u t 1 C ∧
            Recovery (o.pose solo b) (fun d => u d.1 d.2) rain allowed w H P ε N K

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor
