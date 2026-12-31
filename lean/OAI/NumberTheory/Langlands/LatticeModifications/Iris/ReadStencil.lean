module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift

/-!
# Reading a stencil

Entailment and sampling formulations on eras give the stencil desiderata,
by applying them to charges over the years.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Pillar Supply Filter Epic.Crate
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {U : UFrame I}
  {W : ℝ} {X : Cord (Iris.desk U h W)} {A : I → Tokens}
variable {book : Books h.gears} {S T : Type*}
variable {w : Bobbin X A} {z : Booklet h book S} {e : U.Epoch}


namespace Bobbin.Mounted
section
variable (j : w.Mounted z e)
include j

private lemma thrifty : X.Thrifty := .of_pos j.desk j.pos

variable {J : Type*} {a : S → ℝ} {f : J → S → ℝ} {P : X.Cut} {Q : J → X.Cut}

lemma entails (hp : w.Charges z e a P) (hq : ∀ n, w.Charges z e (f n) (Q n))
    (ent : EntailsFee U (z.cost e A) a f) (n : J) :
    X.Below P (Q n) := by
  rw [Cord.Below, j.loss hp (hq n), ← map_zero (Bud.bill U), Bud.lot_eq_bill]
  exact ent n

lemma samples (hp : w.Charges z e a P) (hq : ∀ n, w.Charges z e (f n) (Q n))
    (sam : SamplesFee U (z.cost e A) f a) (B : X.Cut) (hb : ∀ n, X.Below B (Q n)) :
    X.Below B P := by
  apply j.thrifty.of_le
  apply Bud.le_of_bill
  intro ε he
  rw [zero_add]
  obtain ⟨s,hs⟩ := sam ε he
  refine (j.thrifty.left (j.thrifty.meet s Q fun n _ => hb n) P).trans ?_
  rw [j.loss (j.meet s f Q fun n _ => hq n) hp, ← Bud.lot_const]
  exact Bud.lot_mono hs
end

end Bobbin.Mounted

variable {Z : Type}

namespace Stencil
@[expose] def need (s : Stencil Z) (f : Fee Z) (n : ℕ) :=
  eraseFee (s.test f n) (s.d n)

variable {s : Stencil Z} {safe : Fee Z → Prop}

lemma test_small (adm : s.Admissible safe) {f : Fee Z} (hf : SmallFee f) (n : ℕ) :
    SmallFee (s.test f n) :=
  ((hf.add (adm.fee n).smallFee).comp Prod.fst).add
    ((adm.sat n).smallFee.comp Prod.snd)

end Stencil

namespace Bobbin.Mounted

variable {z : Booklet h book (Z × Z)}
variable (j : w.Mounted z e)
include j

variable {s : Stencil Z} {safe : Fee Z → Prop} {target : Fee (Z × Z)}

lemma peel_test (adm : s.Admissible safe) {f : Fee Z} (hf : SmallFee f) (n : ℕ) :
    w.Charges z e (s.need f n)
      (X.peel (s.d n) ((w.arm z e id).pay (s.test f n))) :=
  j.peel (j.pay id (f := s.test f n) (Stencil.test_small adm hf n)) (adm.nonneg n)

lemma backs (adm : s.Admissible safe) (ht : SmallFee target)
    (ent : EntailsFee U (z.cost e A) target (s.need 0)) :
    (w.arm z e id).Backs s target := by
  intro n
  rw [Cord.Below, Cord.Thrifty.delay_gc]
  exact j.entails (j.pay id (f := target) ht) (j.peel_test adm SmallFee.zero) ent n

lemma detects (adm : s.Admissible safe) {f : Fee Z} (hf : SmallFee f) (ht : SmallFee target)
    (sam : SamplesFee U (z.cost e A) (s.need f) target) :
    (w.arm z e id).Detects s f target := by
  intro B hb
  refine j.samples (j.pay id (f := target) ht) (j.peel_test adm hf) sam B fun n => ?_
  rw [Cord.Below, ← Cord.Thrifty.delay_gc]
  exact hb n

end Bobbin.Mounted

namespace Stencil

variable (τ : ℕ → Custodian.Stencil Z Z)

/-- Import an array of stencil offers. -/
@[expose] def decode : Stencil Z :=
  ⟨fun n => (τ n).west,fun n => (τ n).east,fun n => (τ n).off⟩

lemma need_decode (f : Fee Z) :
    (decode τ).need f = fun n => ((τ n).shift f).req Prod.fst Prod.snd := by
  funext n
  rw [need, test, add_comm]; rfl

lemma need_decode_zero :
    (decode τ).need 0 = fun n => (τ n).req Prod.fst Prod.snd := by
  funext n
  rw [need, test, zero_add]; rfl

end Stencil

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
