module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunt

/-!
# Shunts along braids
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup.Scope.Quake

class ShuntingAPI : Prop where
  braid {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) (n : ℕ) :
    ∃ B : ℕ, 0 < B ∧
      ∀ {c : ℝ} {m : ℕ}, m ≤ n →
      ∀ {q r : l.Quake} {s t} {e : q.String s ≃ r.String t}, Braid c m e →
      ∀ {D : Type} (x : D → q.String s), Shunt x (fun d => e (x d)) B c

def StrandShunts {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) (B : ℕ) : Prop :=
  ∀ {c : ℝ} {q r : l.Quake} {s t} {e : q.String s ≃ r.String t},
    Strand c e →
    ∀ {D : Type} (x : D → q.String s), Shunt x (fun d => e (x d)) B c

lemma shunting_of_strand
    (h : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} (l : S.Scope p), ∃ B, StrandShunts l B) :
    ShuntingAPI := by
  constructor
  intro F _ _ S p l n
  obtain ⟨B,hB⟩ := h l
  induction n with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro c m le q r s t e hb D x
    cases hb with
    | nil => exact Shunt.refl x c
    | cons => omega
  | succ n ih =>
    obtain ⟨A,a,hA⟩ := ih
    refine ⟨B * A + B + A, by omega, ?_⟩
    intro c m le q r s t e hb D x
    cases hb with
    | nil => exact (Shunt.refl x c).mono (by omega) le_rfl
    | cons hg hh => exact (hB hg x).trans (hA (Nat.le_of_succ_le_succ le) hh _)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
