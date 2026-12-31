module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview

/-!
# Pointwise comparison of previews under assembly quotient
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

set_option autoImplicit false
open PIT Supply Cuisine Filter Cube
open scoped Ac

section

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]
    (p q : Plan s v Z) (i : ℕ) (active : Qty → Prop) (fee fee' : Qty → Z → ℝ)

structure Chart : Prop where
  spot {x A m E c} (hx : active x) (slot : Slot (M := M) s A m x E c) (z : Z) (a : Bool) (u : ℚ) :
    |(len _).sb (p.spot i z a x u (.word A E)) -
      (len _).sb (q.spot i z a x u (.word A E))| ≤ c * (fee x z - fee' x z)
  defect {x A m E c} (hx : active x) (slot : Slot (M := M) s A m x E c) (z : Z)
      (a : Bool) (u : ℚ) (a' : Bool) (u' : ℚ) :
    |len _ ((p.spot i z a x u (.word A E)).defect (p.spot i z a' x u' (.word A E))) -
      len _ ((q.spot i z a x u (.word A E)).defect (q.spot i z a' x u' (.word A E)))| ≤
      c * (fee x z - fee' x z)
  union {x A m E c} (hx : active x) (slot : Slot (M := M) s A m x E c) (z : Z)
      (a : Bool) (u : ℚ) (a' : Bool) (u' : ℚ) :
    |(len _).sb (p.spot i z a x u (.word A E) ⊔ p.spot i z a' x u' (.word A E)) -
      (len _).sb (q.spot i z a x u (.word A E) ⊔ q.spot i z a' x u' (.word A E))| ≤
      c * (fee x z - fee' x z)
  test {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P}
      {A m x E c z a u} {δ ε ε' : ℝ} (hc : 0 ≤ c)
      (pack : Packed s f A m x E c)
      (hx : ∀ t, active (x t)) (mono : ∀ t t', Edge t t' → x t ≤ x t')
      (diff : ∀ t, fee (x t) z - fee' (x t) z ≤ δ)
      (err : ε' + Fintype.card (Vtx n) * δ ≤ ε)
      (test : q.Previewed i z a x u (strideBox f A E) (ε' * c)) :
    p.Previewed i z a x u (strideBox f A E) (ε * c)

end

class ChartLaw : Prop where
  chart {I : Type} {M : Machine I} [Serre.Available.{0}]
      {s : PIT.Station I} [s.U.CI] {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]
      {p q : Plan s v Z} {i : ℕ} {wide wide' active : Qty → Prop}
      {fee fee' : Qty → Z → ℝ}
      (g : (p.recipe i).Good s wide fee)
      (g' : (q.recipe i).Good s wide' fee')
      (epic : p.epic = q.epic)
      (w : ∀ x, active x → wide x ∧ wide' x)
      (le : ∀ x, active x → ∀ {a y m c}, Swell M s x a y m c →
        ∀ z, (p.recipe i).k x a z ≤ (q.recipe i).k x a z) :
    Chart p q i active fee fee'

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
