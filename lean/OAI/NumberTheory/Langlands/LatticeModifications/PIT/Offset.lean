module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp

/-!
# Whisker-offset BP match
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

theorem Lamp.Bright.wr_finset {B : Bench} {p : Lamp B} (g : p.Bright)
    {X : B.N} {J : Type} (s : Finset J) (U : J → p.Cut X) (E) :
    p.wr (s.sup U) E = s.sup fun j => p.wr (U j) E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact g.wr_bot ..
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, g.wr_sup, ih]

theorem Cable.finset {C : Ac.{0}} [Abel C] {J : Type} [Fintype J]
    {X : J → C} {x} (a : Cable X x) (U) :
    a.cut U = Finset.univ.sup fun j => (a.incl j).push (U j) := by
  apply eq_of_forall_ge_iff; intro; simp [cut_le]

namespace Dial

variable {I J : Type} [Fintype J] {M : Machine I} {i : I} {l : Lamps M}
variable {p q : Pkt (M.N i) Grade}
variable {A : J → Tokens} {X : J → M.N i}
variable (a : Dial M i p A X) {E : M.N i}
variable (b : Dial M i q A (fun j => X j ⊗ₒ E))

def Offset (k : Mor (M.wire i p ⊗ₒ E) (M.wire i q)) :=
  ∀ j, a.cable.incl j ▷ₐ E ≫ₐ k = (tAssoc _ _ _).hom ≫ₐ b.cable.incl j

def offset : IsoA (M.wire i p ⊗ₒ E) (M.wire i q) :=
  (a.cable.map (tRight E)).iso (b.cable.via fun _ => tAssoc ..)

theorem offset_spec : a.Offset b (a.offset b).hom :=
  fun j => (a.cable.map (tRight E)).incl_compare (b.cable.via fun _ => tAssoc ..) j

variable {a b} {k : Mor (M.wire i p ⊗ₒ E) (M.wire i q)}

theorem Offset.packet (h : a.Offset b k) (g : (l i).Bright)
    (P : Plate l) {r : p.idx → Slip M i} {t : q.idx → Slip M i}
    (e : ∀ j, r (a.idx j) = t (b.idx j)) :
    ((l i).eval.map k).push ((l i).wr (P.packet i p r) E) =
      P.packet i q t := by
  rw [← a.cord_cut g, ← b.cord_cut g, Cable.finset, g.wr_finset]
  apply eq_of_forall_ge_iff; intro
  rw [Mor.push_le_iff, Finset.sup_le_iff, Cable.cut_le]
  simp only [Finset.mem_univ,true_implies]
  refine forall_congr' fun j => ?_
  dsimp only [cord,Cable.map]
  rw [← Mor.push_le_iff, e, g.wr_push, Active.wr_passive, ← Mor.seq_push, ← AF.map_seq,
    h, AF.map_seq, Mor.seq_push, g.wr_assoc]

theorem Offset.eq (h : a.Offset b k) : k = (a.offset b).hom :=
  (a.cable.map (tRight E)).ext_out fun j => (h j).trans (offset_spec a b j).symm

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
