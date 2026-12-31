module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit
public import OAI.NumberTheory.Langlands.BT.LimitDefs

/-!
# Tight ultralimits — varying rows

Combine `BT.Limit` for weak and strong limit relations, with
`Row.Limit` to represent rows. See also `LMS.Limit` in the fixed-row case.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

universe u
open Filter

variable {ι : Type*} {u : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D] {t : Bool}

structure VLimit (R : Row.Limit u C D) (S : ∀ i, LMS (C i) t) (T : LMS D) where
  row {a A} (ha : R.Rep a A) : BT.Limit u (fun i => S i (a i)) (T A)
  rep_congr {a b A} {ha : R.Rep a A} (hb : R.Rep b A) {x} {y : ∀ i, S i (b i)} {z}
      (hx : (row ha).Rep x z)
      (h : ∀ᶠ i in u, x i ≍ y i) : (row hb).Rep y z
  rep_act_ae {a b A B} {ha : R.Rep a A} (hb : R.Rep b B) {x z}
      (hx : (row ha).Rep x z) (e : A.Iso B) {y : ∀ i, S i (b i)}
      (he : ∀ᶠ i in u, ∃ f : (a i).Iso (b i), R.Mark e i f ∧ (S i).act f (x i) = y i) :
    (row hb).Rep y (T.act e z)
  rep_sum {a b A B} {ha : R.Rep a A} {hb : R.Rep b B} {x y p q}
      (hx : (row ha).Rep x p) (hy : (row hb).Rep y q)
      (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    (row (R.rep_sum ha hb h g)).Rep (fun i => (S i).sum (g i) (x i) (y i)) (T.sum h p q)
  rep_mul {a b A B} {ha : R.Rep a A} {hb : R.Rep b B} {x y p q}
      (hx : (row ha).Rep x p) (hy : (row hb).Rep y q) :
    (row (R.rep_mul ha hb)).Rep (fun i => (S i).mul (x i) (y i)) (T.mul p q)

namespace VLimit

variable {R : Row.Limit u C D} {S : ∀ i, LMS (C i) t} {T : LMS D} (L : VLimit R S T)
    {a b : ∀ i, Row (C i)} {A B : Row D}

theorem rep_act {ha : R.Rep a A} (hb : R.Rep b B) {x z}
    (hx : (L.row ha).Rep x z) (e : A.Iso B) (f : ∀ i, (a i).Iso (b i))
    (he : ∀ᶠ i in u, R.Mark e i (f i)) :
    (L.row hb).Rep (fun i => (S i).act (f i) (x i)) (T.act e z) :=
  L.rep_act_ae hb hx e (he.mono fun i hi => ⟨f i, hi, rfl⟩)

end VLimit

/-- Existence of limits. -/
class VLimitTheory : Prop where
  exists_vlimit {ι : Type u} {u : Ultrafilter ι}
    {C : ι → Ac.{u}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{u}} [Tensor D] [Rows D]
    (R : Row.Limit u C D) (S : ∀ i, LMS (C i)) : ∃ T, Nonempty (VLimit R S T)

end OAI.NumberTheory.Langlands.LMS
