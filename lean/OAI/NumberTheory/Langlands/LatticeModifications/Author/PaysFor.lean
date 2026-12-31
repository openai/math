module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Same
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance

/-!
# Plates with cost receipts

Paying with a fixed cost bound. When the account is promising
this detects fullness at a weak fee.

This criterion can be checked on a finer epoch: no need to
transfer goodness of entire accounts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open Custodian Epic Mirror Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y : Wire g} {S : Type*}

structure PaysFor (p : Register U g S X) (a : S → ℝ) (E : Plate g X) (r : ℝ) : Prop where
  pays : p.Pays a E
  cost (ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, gap ⊤ (p.pre E i) / p.crate.cash i ≤ r + ε

variable {p : Register U g S X} {q : Register U g S Y} {a : S → ℝ}
  {E : Plate g X} {F : Plate g Y} {r : ℝ}

lemma Copies.paysFor (h : Copies p q) (e : Alike U E F) (s : PaysFor p a E r) :
    PaysFor q a F r where
  pays := h.pays (h.pre e) s.pays
  cost ε he := by
    filter_upwards [h, h.pre e, s.cost ε he] with i hi hEF hc
    refine le_trans (le_of_eq ?_) hc
    refine hi.symm.cost ?_ hEF.symm
    have t {A B : (g i).N} (e : A = B) :
        Same (g i).c.Cut (⊤ : (g i).c.Cut A) (⊤ : (g i).c.Cut B) := by cases e; exact .rfl
    exact t hi.symm.ambient

lemma PaysFor.roll (D : U.Epoch)
    (h : ∀ᶠ i in U.f, PaysFor (issue p (D.inn i)) a E r) :
    PaysFor p a E r where
  pays := Crate.Pays.of_mov D (h.mono fun _ hi => hi.pays)
  cost ε he := D.eventually_iff.mpr (h.mono fun _ hi => hi.cost ε he)

lemma paysFor_iff (hp : p.crate.Healthy) (ha : p.crate.Room a) (hr : p.crate.value a = r) :
    PaysFor p a E r ↔ p.Full a E := by
  subst r
  exact ⟨fun h => hp.full ha h.pays h.cost,
    fun h => ⟨h.1, fun _ he => (Crate.Full.limit h hp ha).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ he))⟩⟩

lemma promising_iff {σ : Type} {O : Pillar.Orchard σ}
    {p : Register U g O.S X} {L : Shelves g} {x} (h : p.Promising O L x)
    {a} (ha : p.crate.Room a) (w : O.weak x a) :
    PaysFor p a E (O.pay x a) ↔ p.Full a E :=
  paysFor_iff h.fiscal.special.healthy ha (h.pay ha w)

end OAI.NumberTheory.Langlands.LatticeModifications.Author
