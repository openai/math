module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabLinear

/-!
# Horizontal chamber prices

For measuring classes with compact support we assume access, among
the priced directions, to the direction of an actual line with good
positivity. Here this is guaranteed by including (in the real span)
at least one rational valid width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Lab AG

variable {R : Roster}

/-- Horizontal chamber dial. -/
structure Dial (S : Shape R) (σ : Type) where
  width : (σ → ℝ) →ₗ[ℝ] (S.Panel → ℝ)

namespace Dial
variable {S : Shape R} {σ : Type} (d : Dial S σ)

structure Valid : Prop where
  nonempty : Nonempty σ
  valide {x} : 0 ≤ x → x ≠ 0 → S.ValidWidth (d.width x)
  reaches : ∃ (w : S.Panel → ℚ), S.ValidWidth (qr w) ∧ qr w ∈ d.width.range

variable {O : Layer S}

def price (X : Special O) := X.hrz.comp d.width

def counter (M : Farm O) : Counter S σ :=
  ⟨O,M,d.price M.special⟩

lemma pull_price {P : Layer S} {X : Special O} {Y : Special P} {f : O.Map P}
    (a : Special.Map f X Y) (h : 1 ≤ (P.level : ℕ∞)) (x) :
    EPicR.pull a.gdMap (d.price Y x) = d.price X x :=
  a.pull_hrz h _

/-- Dial enlargement via a rational matrix. -/
structure Includes [Finite σ] {τ : Type} (e : Dial S τ)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) : Prop where
  nonneg {x} : 0 ≤ x → 0 ≤ rx f x
  lit {x} : 0 ≤ x → x ≠ 0 → rx f x ≠ 0
  equals (x) : e.width (rx f x) = d.width x

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
