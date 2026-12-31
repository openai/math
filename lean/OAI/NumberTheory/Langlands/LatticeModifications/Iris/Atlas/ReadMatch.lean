module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Filament
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# Matched charges

Two fees known to admit common receipts in every applicable era are
charged up to close.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Custodian PIT Pillar Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
  {h : Holders p} {s : Station I} {A : Atlas s h}
variable {F G : Filament I} {m : I → Marker} {S T : Finset ℕ}
variable {Z : Type*}


namespace Atlas

structure Match (A : Atlas s h) (z : Booklet h A.b Z) (a b : Z → ℝ) : Prop where
  left : SmallFee a
  right : SmallFee b
  common : ∀ᶠ t in s.U.f, ∀ α, payOK s.F (A.D.tray t) α →
    let r := z.wallet (A.D.epoch.inn t) α
    ∃ E, r.Full a E ∧ r.Full b E

variable {z : Booklet h A.b Z} {a b : Z → ℝ}

lemma Match.symm (e : A.Match z a b) : A.Match z b a :=
  ⟨e.right,e.left,e.common.mono fun _ k α x => (k α x).imp fun _ => And.symm⟩

namespace Readable

variable {X : Cord A.d} {U : I → Tokens} {w : Bobbin X U} {x : s.F → ℝ}
variable (j : A.Readable z w x)
include j

lemma match_penalty (e : A.Match z a b) :
    ∀ᶠ t in s.U.f, z.penalty A.D.epoch U a b t = 0 := by
  filter_upwards [e.common, j.use.fiscal, j.use.room e.left, j.use.room e.right, j.page]
    with t ec f ra rb p
  obtain ⟨E,ha,hb⟩ := ec _ p
  obtain ⟨_,f⟩ := f
  have k := f.limit (Epic.Crate.Full.penalty_limit ha hb f.special.healthy ra rb)
  simp only [gap_self, Cash.pays, zero_div] at k
  exact tendsto_nhds_unique k tendsto_const_nhds

lemma match_below (e : A.Match z a b)
    {P Q : X.Cut} (hp : w.Charges z A.D.epoch a P)
    (hq : w.Charges z A.D.epoch b Q) : X.Below P Q := by
  rw [Cord.Below, j.loss hp hq]
  exact (Bud.lot_congr (j.match_penalty e)).trans Bud.lot_zero

lemma match_close (e : A.Match z a b)
    {P Q : X.Cut} (hp : w.Charges z A.D.epoch a P)
    (hq : w.Charges z A.D.epoch b Q) : X.Close P Q :=
  ⟨j.match_below e hp hq, j.match_below e.symm hq hp⟩

lemma paid (ha : SmallFee a) :
    w.Charges z A.D.epoch a ((w.arm z A.D.epoch id).pay a) :=
  j.pay id (f := a) ha

lemma match_pay (e : A.Match z a b) :
    X.Close ((w.arm z A.D.epoch id).pay a) ((w.arm z A.D.epoch id).pay b) :=
  j.match_close e (j.paid e.left) (j.paid e.right)

set_option backward.isDefEq.respectTransparency.types false in
lemma match_sup {c : Z → ℝ} (e : A.Match z c (a ⊔ b)) (ha : SmallFee a) (hb : SmallFee b) :
    let p := w.arm z A.D.epoch id
    X.Close (p.pay c) (p.pay a ⊓ p.pay b) :=
  j.match_close e (j.paid e.left) (j.inf (j.paid ha) (j.paid hb))

end Readable
end Atlas

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
