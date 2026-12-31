module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
public import OAI.NumberTheory.Langlands.Stored.Active

/-! # Support of an entry -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual

open scoped Ac

variable {S : Store.{0}} {N C : Ac.{0}} [Tensor N] {F : AF N C}
  {G : Type} [AddCommGroup G] {R : Graded N G} {A : Active F}
  {x y : Atom N G}
  (D : Stored S A) {t : S.Region}
variable {u v : N} {g : G} {f : Car R A g u v}

lemma supports_regrade (h : D.Supports t f.arr) {g'} (e : g = g') :
    D.Supports t (f.regrade e).arr := by cases e; exact h

lemma supports_whiskL (a) (h : D.Supports t f.arr) :
    D.Supports t (f.whiskL a).arr :=
  (h.wl _).seq (D.supports_passive ..)

lemma supports_whiskR (a) (h : D.Supports t f.arr) :
    D.Supports t (f.whiskR a).arr :=
  (D.supports_passive _ _).seq ((supports_whiskL D _ h).seq (D.supports_passive ..))

lemma supports_ofEq (e : x.g = y.g) {a : Mor (F x.aux) (F y.aux)}
    (h : D.Supports t a) : D.Supports t (Ent.ofEq R A e a).arr :=
  supports_regrade D (f := Car.pure R A a) (h.seq (D.supports_passive ..)) _

end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual
