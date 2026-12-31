module

public import OAI.NumberTheory.Langlands.Separation.Primitive
public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.BiproductWidth

@[expose] public section

namespace OAI.NumberTheory.Langlands.Separation

open Filter

def PermSeedAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (κ δ : ℝ) (A : ℕ) (H : ℝ) (m : ℕ) : Prop :=
  ∀ r > 0, A*r ≤ m →
  ∀ (I J : Type) [Finite I] [Finite J], Nat.card I = 2^m → Nat.card J = 2^r →
  ∀ (P : MatIso (J × I) (J × I)) (s : Finset (MatIso I I)), s.card^A ≤ 2^m →
  ∃ E : C, 0 < len C E ∧
    ∃ F : Score (Sb (copies I E)),
      F.InRange (-1) 1 ∧
      (∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧ κ ≤ F.width x) ∧
      ((F.replicate J).nd2 (P.act (F.replicate J)))^2 * m ≤ H*r ∧
      ∀ g ∈ s, F.nd2 (g.act F) ≤ δ

def UniformPermSeed (p : ClassPred) : Prop :=
  ∃ κ > 0, ∀ δ > 0, ∃ A > 0, ∃ H > 0, ∀ᶠ m in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      p C → PermSeedAt C κ δ A H m

universe u

class PermSeedAPI : Prop where
  from_weak (p : ClassPred.{u}) : UniformWeak p → UniformPermSeed p
  separating : UniformWeak.{u} (fun C => Separating C)

end OAI.NumberTheory.Langlands.Separation
