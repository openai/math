module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year

/-!
# Vaults: global ambient coordinates at every grade

Fix a grade on a given tray. This selects a column, i.e. an ambient
two-sided syntax for a signed page. `deposit`: include into quotient
column then apply chart's chosen section into ambient column.
`withdraw` reverses these steps. They grant a convenient total syntax
for every grade, even outside the word set: then both maps are zero
and we use the empty word's column. For scope against other trays
we even give these a value (zero) on any wrong tray.

Entry expressions can thus be treated like active arrows between
global wires, via `lift`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust PIT
open scoped Classical

variable {K : Ac.{0}} [Tensor K]

namespace Supply.Tray

def voucher (T : Tray) (g : Grade) : Tokens :=
  if h : IsDeg T.kit.tokens g then h.choose else ∅

theorem voucher_eq {T : Tray} {A : Tokens} (ha : A ⊆ T.kit.tokens) :
    T.voucher (deg A) = A := by
  have h : IsDeg T.kit.tokens (deg A) := ⟨A, ha, rfl⟩
  rw [voucher,dite_eq_left h]
  exact deg_injective h.choose_spec.2

end Supply.Tray

namespace Dust

abbrev Mill.safeCol (m : Mill K Badge) (c : Cell Badge) := (m.cell c).col

variable {N : Ac.{0}} [Tensor N] {m : Mill K Badge} {G : TFun K N}

abbrev Chart.stow (q : Chart m G) (c : Cell Badge) :
    Mor (q.weave.v c) (G (m.safeCol c)) :=
  q.weave.inc c ≫ₐ (q.col c).up

abbrev Chart.draw (q : Chart m G) (c : Cell Badge) :
    Mor (G (m.safeCol c)) (q.weave.v c) :=
  (q.col c).down ≫ₐ q.weave.retract c

end Dust

def Costumer.collect (E : Costumer K) (T : Tray) (g : Grade) : K :=
  (E.mill T).safeCol (T.cell (T.voucher g))

namespace Costume

variable {E : Costumer K} {S : Script}
variable (x : Costume E S) (a : S.Record) (T : Tray) (g : Grade)

def billAt (A : Tokens) :
    Mor (x.wire (E.currency T A)) ((x.gear a).v (deg A)) :=
  if h : T = a.tray then castArrow (by rw [h]) rfl (x.bill a A) else 0

@[simp] theorem billAt_self (A) : x.billAt a a.tray A = x.bill a A := by
  rw [billAt,dite_eq_left rfl]; rfl

abbrev DepositOK : Prop :=
  T = a.tray ∧ IsDeg a.tray.kit.tokens g ∧
    (x.weave a).v (a.tray.cell (a.tray.voucher g)) = (x.gear a).v g

def deposit :
    Mor ((x.gear a).v g) (x.wire (E.collect T g)) :=
  let c := a.tray.cell (a.tray.voucher g)
  if h : x.DepositOK a T g then
    castArrow h.2.2 (by rw [h.1]; rfl) ((x.chart a).stow c)
  else 0

def withdraw :
    Mor (x.wire (E.collect T g)) ((x.gear a).v g) :=
  let c := a.tray.cell (a.tray.voucher g)
  if h : x.DepositOK a T g then
    castArrow (by rw [h.1]; rfl) h.2.2 ((x.chart a).draw c)
  else 0

variable {X Y Z : K}

abbrev Msg (X Y : K) := x.B.Arr (x.wire X) (x.wire Y)

abbrev atom (c : Atom K Grade) : Atom x.B.N Grade := ⟨c.g, x.wire c.aux⟩

abbrev entry (c d : Atom K Grade) := Ent (x.gear a) x.B.A (x.atom c) (x.atom d)

def pair (f : x.Msg X Y) (g : x.Msg X Z) : x.Msg X (bip Y Z) :=
  f ≫ₐ x.B.F.map (x.wire.map bip.inl) + g ≫ₐ x.B.F.map (x.wire.map bip.inr)

abbrev range (v : x.View) (f : x.Msg X Y) := ((x.eye v).map f).range

def lift (c d : Atom K Grade) (f : x.entry a c d) :
    x.Msg c.aux (d.aux ⊗ₒ E.collect T (d.g - c.g)) :=
  f.arr ≫ₐ x.B.F.map
    (x.wire d.aux ◁ₐ x.deposit a T (d.g - c.g) ≫ₐ (x.wire.mul ..).hom)

end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
