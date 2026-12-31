module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Accrue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Home

/-!
# The payroll of a paid transaction

Salary calculations on arbitrary articles through the intrinsic recipe.
The only article data needed are representation and coefficient price.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open DG Test Wall Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)
    {C : DGCat.{0}} [Stable C] (P : Price C.triCat)

/-- Intrinsic support criterion. -/
def Confined (d : Q.E) (X : (T.Rep C).Obj) :=
  ∃ n : ℕ, 0 < n ∧ Dark (m (n • d)) X

/-- A payroll entry for an article is computed as follows.

* Disassemble the article through support by an extension tree.
  `Confined` is the criterion of support: apply the article
  to a packet-relief arrow and test for zero (enhanced).
* At a supported leaf:
  * Evaluate the article at packets: a coefficient charge at the result,
    divided by packet rank (rank-one packets exist at all labels).
  * Interpolate as a polynomial of the packet label.
  * Apply the prescribed differentiation to the polynomial.
* Add. -/
abbrev Payroll (s : Q.desk.Script) :=
  Accrue (T.Rep C).triCat (Confined Q T m) (T.Represents P) s

open Counter.Covenant

structure Audited (a : T.Feasible C) : Prop where
  ranked : T.Ranked
  confine (d X) : Confined Q T m d X ↔ (cash Q T m P a).sp d X
  interpolate (X p) :
    T.Represents P X p ↔ (cash Q T m P a).home.P.χ X = p
  formula {s} (hs : Q.desk.Sound s) (X p) :
    Payroll Q T m P s X p ↔ (cash Q T m P a).register.read s X = p

class PayrollLaw : Prop extends ReliefLaw where
  audited {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    {T : Test Q.ι} {m : Q.E → T.Push} {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
    {a : T.Feasible C} {n : ℕ} :
    T.Rich n → P.Complete → (cash Q T m P a).Valid n → Audited Q T m P a

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
