module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rect
public import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Rectangular credit under active viewer changes

Suppose an active change of wire (in the coefficient category) carries one
binary passive kernel to another. We want to transport rectangular credit.
The key observation is that after padding by the battery witnessing
liberation, the opened change is a **passive** arrow, so rectangular credit
transports to the padded kernel; then one can cancel the battery.

`Duel` abstracts this. The proof from padding uses the following hypotheses:
* the functor is exact and reflects subobjects;
* the bank preserves product map pushforwards, swaps and unit-length padding;
* individual active arrows become passive after opening.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F}

/-- Preservation of credit by an active change in one slot, when the resulting
kernel is passive. -/
structure Duel (bank : Bank S) (A : Active F) : Prop where
  left {X X' Y} (α : Mor (F X) (F X')) {U : Sb (X ⊗ₒ Y)} {V} {e} :
    (A.wr α Y).push (F.sub U) = F.sub V →
    bank U e → bank V e
  right {X Y Y'} (β : Mor (F Y) (F Y')) {U : Sb (X ⊗ₒ Y)} {V} {e} :
    (A.wl X β).push (F.sub U) = F.sub V →
    bank U e → bank V e


structure Bank.Padded [Measured S] (bank : Bank S) : Prop where
  push {X Y X' Y'} (f : Mor X X') (g : Mor Y Y') {U e} :
    bank U e → bank ((f ⊗ₐ g).push U) e
  swap {X Y} {U : Sb (X ⊗ₒ Y)} {e} :
    bank U e → bank ((tBraid X Y).hom.push U) e
  pad {X Y} {U : Sb (X ⊗ₒ Y)} {e} (B : S) :
    len S B = 1 → (bank (padR B U) e ↔ bank U e)

def Releases [Measured S] (A : Active F) :=
  ∀ ⦃X Y⦄ (α : Mor (F X) (F Y)),
    ∃ (B : S) (_ : len S B = 1) (u : IsoA (F (tUnit S)) (F B)),
      ∃ f, F.map f = A.openR u α



variable {X X' Y Y' B : S} (A) (u : IsoA (F (tUnit S)) (F B))

omit [Abel S] [Abel E] in
lemma open_slot (X : S) (β : Mor (F Y) (F Y')) :
    A.openR u (A.wl X β) ≫ₐ F.map (tAssoc X Y' B).hom =
      F.map (tAssoc X Y B).hom ≫ₐ A.wl X (A.openR u β) := by
  simp only [A.openR_eq, A.wl_seq, Mor.seq_assoc]
  rw [A.wl_assoc, raₐ% A.w_assoc, raₐ% A.wl_assoc]

lemma pushed_battery (ex : F.Exact) (U : Sb X) :
    F.sub ((tRight B).sub U) = (A.addIso u X).hom.push (F.sub U) := by
  change F.sub ((U.incl ▷ₐ B).range) = (A.addIso u X).hom.push (F.map U.incl).range
  rw [ex.sub_range, ← A.openR_passive u, Active.openR, Mor.range_seq,
    (A.addIso ..).inv_epic.range, Mor.push_top, Mor.range_seq]


namespace Bank.Padded
variable [Measured S] {bank : Bank S} {A}
  (h : Bank.Padded bank) (rel : Releases A) (ex : F.Exact) (faith : F.Faithful)
include h rel ex faith

lemma right (β : Mor (F Y) (F Y')) {U : Sb (X ⊗ₒ Y)} {V e}
    (hv : (A.wl X β).push (F.sub U) = F.sub V)
    (hu : bank U e) : bank V e := by
  obtain ⟨B,lenB,u,f,hf⟩ := rel β
  suffices eq : (aid X ⊗ₐ f).push (padR B U) = padR B V by
    apply (h.pad B lenB).mp
    rw [← eq]
    exact h.push _ _ ((h.pad B lenB).mpr hu)
  apply faith.sub_injective
  have slot : F.map (aid X ⊗ₐ f) = A.wl X (A.openR u β) := by
    rw [← hf, A.wl_passive]
  simp only [padR, ex.sub_push, pushed_battery A u ex, F.map_seq, slot, ← hv, ← Mor.seq_push]
  rw [Mor.seq_assoc, ← open_slot]
  simp [Active.openR]


theorem duel : Duel bank A where
  right β := h.right rel ex faith β
  left := by
    intro X X' Y α U V e hv hu
    suffices ok : bank ((tBraid _ _).hom.push V) e by
      have := h.swap ok
      rwa [← Mor.seq_push, tSymmetry, Mor.aid_push] at this
    refine h.right rel ex faith α ?_ (h.swap hu)
    rw [ex.sub_push, ex.sub_push, ← hv, ← Mor.seq_push, ← Mor.seq_push,
      A.wr_braid]

end Bank.Padded
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
