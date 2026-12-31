module

public import OAI.NumberTheory.Langlands.StarRAM
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# The diagonal splitting arrow and fee bills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac

variable {C : Ac} [Abel C] {ι : Type*} [Finite ι]

namespace Diagonal

open CategoryTheory.Langlands

abbrev carrier (ι : Type*) [Finite ι] (X : C) : C := bipro (fun _ : ι => X)
omit [Abel C] in
def incl (X : C) (i : ι) : Mor X (carrier ι X) := bipro.incl (fun _ => X) i

section

variable [Tau C] {X : C}

def bill (X : C) (t : ι → ℝ) : Mor (carrier ι X) X :=
  bipro.desc (fun i => tau (t i) X)

omit [Abel C] in
lemma incl_bill (t : ι → ℝ) (X : C) (i : ι) :
    incl X i ≫ₐ bill X t = tau (t i) X :=
  bipro.incl_desc (fun i => tau (t i) X) i

lemma bill_push (t : ι → ℝ) (x : ι → Sb X) (u : Sb X) :
    (bill X t).push (Sb.prodPi x) ≤ u ↔ ∀ i, (tau (t i) X).push (x i) ≤ u := by
  simp_rw [Mor.push_le_iff]
  rw [Sb.prodPi_le_iff]
  change (∀ i, x i ≤ (incl X i).pull ((bill X t).pull u)) ↔ _
  simp_rw [← Mor.seq_pull, incl_bill]

end

variable [StarTensor C] {X Y Z : C}

def arrow (ι : Type*) [Finite ι] (f : Mor Z (X ⋆ₒ Y)) :
    Mor (carrier ι Z) (carrier ι X ⋆ₒ carrier ι Y) :=
  bipro.desc (fun i => f ≫ₐ incl X i ⋆ₐ incl Y i)

variable (f : Mor Z (X ⋆ₒ Y))

omit [Abel C] in
lemma incl_arrow (i : ι) :
    incl Z i ≫ₐ arrow ι f = f ≫ₐ incl X i ⋆ₐ incl Y i :=
  bipro.incl_desc (fun i => f ≫ₐ incl X i ⋆ₐ incl Y i) i

variable [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [WindowTensor C]

lemma arrow_rel (x : ι → Sb X) (y : ι → Sb Y) (z : ι → Sb Z) :
    (arrow ι f).staram.rel (Sb.prodPi x) (Sb.prodPi y) (Sb.prodPi z) ↔
      ∀ i, f.staram.rel (x i) (y i) (z i) := by
  rw [Mor.staram_rel, Sb.prodPi_le_iff]
  apply forall_congr'
  intro i
  change z i ≤ (incl Z i).pull _ ↔ _
  rw [← Mor.seq_pull, incl_arrow, Mor.seq_pull, Sb.fence_pull]
  simp only [incl, Sb.pull_incl_prodPi]
  rfl

private lemma tau_star_right (u) (X Y : C) : tau u (X ⋆ₒ Y) = tau u X ▷ₛ Y := by
  apply (sBraid X Y).hom_monic.cancel.mp
  rw [sBraid_nat, tau_nat, tau_star]

lemma square_bill (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, z i = x i + y i) :
    arrow ι f ≫ₐ bill X x ⋆ₐ bill Y y = bill Z z ≫ₐ f := by
  apply bipro.ext_out
  intro i
  change incl Z i ≫ₐ _ = incl Z i ≫ₐ _
  rw [← Mor.seq_assoc, incl_arrow, Mor.seq_assoc, ← sMap_seq, incl_bill, incl_bill,
    ← Mor.seq_assoc (incl Z i), incl_bill, tau_nat, h, tau_add (hx i) (hy i),
    tau_star_right (x i), tau_star (y i), ← sMap_seq, Mor.seq_aid, Mor.aid_seq]

end Diagonal

end OAI.NumberTheory.Langlands.LatticeModifications
