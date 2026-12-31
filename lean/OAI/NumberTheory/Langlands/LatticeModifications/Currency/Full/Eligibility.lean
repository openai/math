module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.FullAPI
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Passivity

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-!
# Two-slot lifts from separate slot criteria
-/

namespace Full

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {x y u : Venue.{1} d r} {M : Type}

abbrev standard (x : Venue.{1} d r) (i : x.ix) : Slot (.id S) x :=
  ⟨i,x.hall.wire i,IsoA.refl _⟩

/-- Has compatible lifts of the kernel at this pair of gauges. -/
def Mix (D : Deal x.hall y.hall M) (a : Slot (.id S) x) (b : Slot (.id S) y) :=
  ∀ ω, ∃ U, Swivel d a.twist b.twist (F.sub U) (F.sub (D.ker a.idx b.idx ω))

namespace Mix

variable {D : Deal x.hall y.hall M} {a : Slot (.id S) x} {b : Slot (.id S) y}

lemma standard_pair (D : Deal x.hall y.hall M) (i j) :
    Mix D (standard x i) (standard y j) :=
  fun _ => ⟨_,Swivel.refl ..⟩

lemma swap (h : Mix D a b) (he : F.Exact) : Mix D.swap b a := by
  intro ω
  obtain ⟨U,hU⟩ := h ω
  use (tBraid _ _).hom.push U
  have e : D.swap.ker b.idx a.idx ω = (tBraid _ _).hom.push (D.ker a.idx b.idx ω) := by
    change (tBraid _ _).hom.pull _ = _
    rw [← (tBraid ..).hom_monic.pull_push ((tBraid ..).hom.push _), ← Mor.seq_push,
      tSymmetry,Mor.aid_push]
  rw [e,he.sub_push,he.sub_push]
  exact hU.swap

/-- Combine the lifts for changing either gauge. -/
lemma both (hx : Mix D a (standard y b.idx)) (hy : Mix D (standard x a.idx) b)
    (latch : Latch d) : Mix D a b := by
  intro ω
  obtain ⟨U,h⟩ := hy ω
  obtain ⟨V,g⟩ := hx ω
  change Swivel d (.refl _) b.twist (F.sub U) (F.sub (D.ker a.idx b.idx ω)) at h
  have g' : Swivel d a.twist.symm (.refl _) (F.sub (D.ker a.idx b.idx ω)) (F.sub V) :=
    g.symm
  have v := h.trans g'
  rw [IsoA.refl_trans,IsoA.trans_refl] at v
  obtain ⟨W,e⟩ := v.middle_passive latch
  have u : Swivel d a.twist (.refl _) (F.sub W) (F.sub U) := by
    rw [e]
    exact v.left.symm
  have u' := u.trans h
  erw [IsoA.trans_refl,IsoA.refl_trans] at u'
  exact ⟨W,u'⟩

end Mix

variable {bank : Bank S} [GeneralizedBooleanAlgebra M]

/-! ## Individual slots

Give a condition on a single slot ensuring lifts exist with every standard
slot (opposite) and even with every slot meeting the same condition.
-/

/-- For one new slot, we can already lift against a grid opposite,
projecting at price P, in some gauges.

Only screen and index fields of booth data are used.
One can fill price by P, edges by zero.
-/
def Eligible (D : Deal x.hall y.hall M) (P : Price x.cat) (b : Slot (.id S) y) :=
  ∃ g : Booth x.hall, g.screen.Projects P ∧
    ∀ l, ∃ W α, Mix D ⟨g.idx l,W,α⟩ b

variable [DetectAPI] [TensorMeasured S] {a : Slot (.id S) x} {b : Slot (.id S) y}
  {D : Deal x.hall y.hall M} {P : Price x.cat} {Q : Price y.cat}

lemma mix_all (latch : Latch d) (reserve : T.Bank r)
    (good : D.Good bank) (cost : Controlled x.hall P)
    (h : Eligible D P b) (i : x.ix) : Mix D (standard x i) b := by
  obtain ⟨g,hg,lifts⟩ := h
  have detects : x.Detects g.idx (fun k => D.ker k b.idx) :=
    DetectAPI.propagate good { g with price := P } hg cost b.idx
  intro ω
  refine passivity latch good.left.scale.exact reserve detects (α := b.twist) ?_ i ω
  intro j m
  obtain ⟨_,_,hj⟩ := lifts j
  obtain ⟨_,v⟩ := hj m
  exact ⟨_,v.right⟩

lemma mix_both (latch : Latch d) (reserve : T.Bank r)
    (good : D.Good bank) (cx : Controlled x.hall P) (cy : Controlled y.hall Q)
    (ha : Eligible D.swap Q a) (hb : Eligible D P b) : Mix D a b := by
  have left := (mix_all latch reserve good.swap cy ha b.idx).swap good.left.scale.exact
  rw [Deal.swap_swap] at left
  exact Mix.both left (mix_all latch reserve good cx hb _) latch

end Full
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
