module

public import OAI.NumberTheory.Langlands.LatticeModifications.Apron
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Apron step under extension and sum -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Apron

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] (P : Apron N)

private theorem prepend (x a : N) (w : N)
    (f g : Mor (P.plug x ⊗ₒ a) w) :
    (P.fit x).hom ▷ₐ a ≫ₐ f = (P.fit x).hom ▷ₐ a ≫ₐ g → f = g := by
  intro h
  have H := congrArg ((P.fit x).inv ▷ₐ a ≫ₐ ·) h
  rw [← Mor.seq_assoc, ← Mor.seq_assoc _ _ g,← wr_seq, IsoA.inv_hom] at H
  simpa using H

theorem fit_step (x a : N) :
    (P.fit x).hom ▷ₐ a ≫ₐ (P.step x a).hom =
      (tAssoc ..).hom ≫ₐ (P.fit _).hom := by
  change _ ≫ₐ ((P.fit x).inv ▷ₐ a ≫ₐ (tAssoc ..).hom) ≫ₐ (P.fit _).hom = _
  rw [Mor.seq_assoc,← Mor.seq_assoc,← wr_seq, IsoA.hom_inv]
  simp

private theorem fit_extend (x z : N) :
    ((P.extend z).fit x).hom =
      (tAssoc ..).hom ≫ₐ z ◁ₐ (P.fit x).hom ≫ₐ (tBraid ..).hom := rfl

theorem step_extend (x a z : N) :
    ((P.extend z).step x a).hom =
      (tSwapRight (P.plug x) z a).hom ≫ₐ (P.step x a).hom ▷ₐ z := by
  apply prepend (P.extend z) x a
  rw [fit_step,fit_extend,fit_extend,tSwapRight_hom]
  simp only [wr_seq,Mor.seq_assoc]
  rw [← tBraid_nat (aid z) (P.step x a).hom]
  rw [← raₐ% wr_seq (tBraid z _).hom,tSymmetry]



  rw [tMap_aid,Mor.aid_seq,raₐ% tAssoc_nat₂ z _,← raₐ% wl_seq z,fit_step,
    raₐ% wl_seq z,raₐ% tPentagon z _ _ _]

variable {ι : Type*} [Finite ι] (p : ι → Apron N)

theorem incl_step_sum (i : ι) (x a : N) :
    bipro.incl (fun i => (p i).plug x) i ▷ₐ a ≫ₐ ((sum p).step x a).hom =
      ((p i).step x a).hom ≫ₐ bipro.incl (fun i => (p i).plug (x ⊗ₒ a)) i := by
  apply prepend (p i) x a
  rw [← raₐ% wr_seq,← incl_fit_sum,raₐ% wr_seq,fit_step,
    raₐ% fit_step (p i),raₐ% tAssoc_nat₁,incl_fit_sum]

end OAI.NumberTheory.Langlands.LatticeModifications.Apron
