module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reading
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PadRect

/-!
# Authenticating a gauge kernel through passive openings

Adapt the criterion `Swivel.iff_openPair` to the left/right convention
of `ReadThrough.battery`. Also allow reading in the opposite orientation.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel

open CategoryTheory.Langlands

open scoped Ac

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E] {F : AF S E}
    {A : Active F} {T : Store} {d : Stored T A}
    {X X' Y Y' : S} {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}

/-- Orient a rotation for vertex kernel readings. Here `p` is supplied in X × Y
orientation; `q` is the menu contact kernel, in Y' × X' orientation. -/
lemma swap_payload (hF : F.Exact) (p : Sb (X ⊗ₒ Y)) (q : Sb (Y' ⊗ₒ X')) :
    Swivel d α β (F.sub p) (F.sub ((tBraid _ _).hom.pull q)) ↔
    Swivel d β α (F.sub ((tBraid _ _).hom.pull p)) (F.sub q) := by
  constructor <;> {
    intro h
    have t := h.swap
    rw [← hF.sub_push, ← hF.sub_push, (IsoA.hom_epic _).push_pull,
        IsoA.push_eq_pull, tBraid_inv] at t
    exact t }

variable [TensorExact S] {B C : S}

private lemma pad_head (u : Sb (X ⊗ₒ Y)) (B C : S) :
    padR C (headCut u B) =
      ((tBraid B X).hom ▷ₐ _).push (padR C (padL B u)) := by
  unfold headCut
  rw [right_swap B, ← Mor.seq_push, tBraid_nat, Mor.seq_push,
    ← Mor.seq_push (tBraid ..).hom (tBraid ..).hom, tSymmetry, Mor.aid_push, padR_push, tMap_aid]

variable (d) (ex : F.Exact) (faith : F.Faithful)
    (p : IsoA (F (tUnit S)) (F B)) (q : IsoA (F (tUnit S)) (F C))
    {f : IsoA (X ⊗ₒ B) (X' ⊗ₒ B)} {g : IsoA (Y ⊗ₒ C) (Y' ⊗ₒ C)}
    (hf : F.map f.hom = A.openR p α.hom) (hg : F.map g.hom = A.openR q β.hom)

include ex faith hf hg

lemma iff_openPairLR (u : Sb (X ⊗ₒ Y)) (v : Sb (X' ⊗ₒ Y')) :
    Swivel d α β (F.sub u) (F.sub v) ↔
    ((flipReader f).hom ⊗ₐ g.hom).push (padR C (padL B u)) = padR C (padL B v) := by
  have h := ((tBraid B X').tensor (.refl (Y' ⊗ₒ C))).hom_monic.push_injective
  rw [← h.eq_iff, IsoA.tensor_hom, IsoA.refl_hom,
    iff_openPair d ex faith p q _ _ hf hg, pad_head, pad_head]
  rw [← Mor.seq_push, tMap_seq_tMap, ← Mor.seq_push, tMap_seq_tMap]
  simp only [flipReader, IsoA.trans_hom, Mor.aid_seq, Mor.seq_aid, Mor.seq_assoc, tSymmetry]

/-- Criterion oriented toward the menu's verification path.
Here u is the user kernel, v the menu kernel. The menu orders lines Y' then X'. -/
lemma iff_openPairMenu (u : Sb (X ⊗ₒ Y)) (v : Sb (Y' ⊗ₒ X')) :
    Swivel d α β (F.sub u) (F.sub ((tBraid _ _).hom.pull v)) ↔
    ((flipReader g).hom ⊗ₐ f.hom).push (padR B (padL C ((tBraid _ _).hom.pull u))) =
      padR B (padL C v) :=
  (swap_payload ex u v).trans (iff_openPairLR d ex faith q p hg hf _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
