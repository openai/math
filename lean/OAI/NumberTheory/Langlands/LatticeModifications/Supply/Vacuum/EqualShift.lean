module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.ShiftRow

/-!
# Changing by isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

/-- From old f to new g; vertical arrows point new to old. -/
def Wrap (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X' ⊗ₒ Y') Z')
    (x : IsoA X' X) (y : IsoA Y' Y) (z : IsoA Z' Z) : Prop :=
  g ≫ₐ z.hom = x.hom ⊗ₐ y.hom ≫ₐ f

variable {c : Cost N} {t : Option ℝ} {e : ℝ} {z : IsoA Z' Z}

namespace Wrap
variable {f : Mor (X ⊗ₒ Y) Z} {g : Mor (X' ⊗ₒ Y') Z'}
  {x : IsoA X' X} {y : IsoA Y' Y}

lemma lift (k : Wrap f g x y z) (p : Mor A (Y' ⊗ₒ D)) :
    one f (p ≫ₐ y.hom ▷ₐ D) ≫ₐ z.inv ▷ₐ D =
      x.inv ▷ₐ A ≫ₐ one g p := by
  rw [one_push,one_post,one_left,Mor.seq_assoc]
  apply congrArg (fun a => one a p)
  apply z.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,
      Mor.seq_assoc,k,←Mor.seq_assoc,← tMap_seq,IsoA.inv_hom,Mor.aid_seq]

lemma lift_through (k : Wrap f g x y z) (p : Mor A (Y' ⊗ₒ E)) (q : Mor D (A ⊗ₒ D)) :
    one f (through (p ≫ₐ y.hom ▷ₐ E) q) ≫ₐ z.inv ▷ₐ _ =
      x.inv ▷ₐ D ≫ₐ one g (through p q) := by
  rw [← lift k,through,through,wr_seq,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,tAssoc_nat,tMap_aid]

lemma loss (m : c.Meter) (k : Wrap f g x y z) (p : Mor A (Y' ⊗ₒ D)) :
    c.loss (one f (p ≫ₐ y.hom ▷ₐ D)) = c.loss (one g p) := by
  rw [Cost.loss,Cost.loss,m.rank_tensor,m.rank_tensor,m.rank_iso x,
    m.cost_square ((tRight A).map_isIso x.inv_isIso)
      ((tRight D).map_isIso z.inv_isIso) (lift k p)]

lemma high (m : c.Meter) (k : Wrap f g x y z) (h : High c f e) : High c g e := by
  obtain ⟨v,r,h⟩ := h
  refine ⟨⟨_,v.val ≫ₐ y.inv ▷ₐ _⟩,r,?_⟩
  change c.loss (one g (v.val ≫ₐ _)) ≤ e
  rw [←loss m k,Mor.seq_assoc,←wr_seq,IsoA.inv_hom,tMap_aid,Mor.seq_aid]
  exact h

lemma ok (m : c.Meter) {p : Mor A (Y' ⊗ₒ D)} (h : OK c t p) (y : IsoA Y' Y) :
    OK c t (p ≫ₐ y.hom ▷ₐ D) :=
  ok_post m h (y.tensor (IsoA.refl _))

lemma single (m : c.Meter) (k : Wrap f g x y z) (h : Single c f t e) : Single c g t e := by
  intro E P p r kp v hv
  have d := h _ r (ok m kp y) _ hv
  rw [Cost.loss,m.rank_tensor,m.cost_square _ _ (lift_through k ..)] at d
  · rw [Cost.loss,m.rank_tensor,m.rank_iso x]
    exact d
  · exact (tRight _).map_isIso x.inv_isIso
  · exact (tRight _).map_isIso z.inv_isIso

end Wrap

lemma wrap_row {ι : Type} [Fintype ι] (m : c.Meter)
    {X X' Y Y' : ι → N} {f : ∀ i, Mor (X i ⊗ₒ Y i) Z} {g : ∀ i, Mor (X' i ⊗ₒ Y' i) Z'}
    {x : ∀ i, IsoA (X' i) (X i)} {y : ∀ i, IsoA (Y' i) (Y i)} {n : ι → ℕ}
    (k : ∀ i, Wrap (f i) (g i) (x i) (y i) z)
    (h : Row c f n t e) : Row c g n t e := by
  intro E P p r kp v hv
  let q i := p i ≫ₐ (y i).hom ▷ₐ E
  have d := h q r (fun i => Wrap.ok m (kp i) (y i)) _ hv
  have s : row (fun j : Copies n => f j.1) (fun j => through (q _) (leg v j)) ≫ₐ z.inv ▷ₐ _ =
      bipro.map (fun j : Copies n => (x j.1).inv ▷ₐ _) ≫ₐ
        row (fun j => g j.1) (fun j => through (p _) (leg v j)) := by
    apply bipro.ext_out; intro j

    rw [← Mor.seq_assoc,row,bipro.incl_desc, ← Mor.seq_assoc _ (bipro.map _),bipro.incl_map,
      Mor.seq_assoc,row,bipro.incl_desc]
    exact (k _).lift_through _ _
  rw [Cost.loss,rank_sources m _ hv.rank] at d ⊢
  rw [←m.cost_post _ (show (z.inv ▷ₐ (E ⊗ₒ v.carrier)).IsIso from
    (tRight _).map_isIso z.inv_isIso),s] at d
  refine le_trans (sub_le_sub (sum_le_sum fun j _ => (m.rank_iso (x j.1)).le)
    (m.cost_seq_r ..)) d


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
