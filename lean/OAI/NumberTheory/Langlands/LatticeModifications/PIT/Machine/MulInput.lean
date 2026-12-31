module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.TurnCap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.ReleaseAuth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.RibReel
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Input a column vector into product

For any active arrow 1 ⟶ value(q), there is a matrix p ⟶ p * q
which evaluates exactly as tensoring the arrow on the right, then
the canonical comparison map.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)
    {p q : Pkt (M.N i) Grade}

private lemma turn_unit (x y : Atom (M.N i) Grade) (h : x.g = y.g)
    (d : IsoA (x.aux ⊗ₒ tUnit _) y.aux) :
    M.turn i (tUnit _) x y h d =
      (tRUnit _).hom ≫ₐ (M.spindle i x y h ((tRUnit _).symm.trans d)).hom := by
  rcases x with ⟨g,X⟩
  rcases y with ⟨k,Y⟩
  change g = k at h
  subst k
  let V := (M.R i).v g
  change (tAssoc X V _).hom ≫ₐ X ◁ₐ (tBraid _ _).hom ≫ₐ
      (tAssoc _ _ _).inv ≫ₐ d.hom ▷ₐ _ ≫ₐ Y ◁ₐ aid V =
    (tRUnit _).hom ≫ₐ ((tRUnit _).inv ≫ₐ d.hom) ▷ₐ V
  strings

private lemma reel_unit {k : Mor (M.wire i p ⊗ₒ tUnit _) (M.wire i q)}
    (h : M.Rewinds i p q (tUnit _) k) :
    ∃ d : PktPerm p q, k = (tRUnit _).hom ≫ₐ (M.reel i d).hom := by
  obtain ⟨e,h⟩ := h
  choose g u v using h
  let d : PktPerm p q := ⟨e,g,fun j => (tRUnit _).symm.trans (u j)⟩
  refine ⟨d, M.extend_ext i p _ _ _ _ fun j => ?_⟩
  rw [v j, M.turn_unit, ← Mor.seq_assoc _ (tRUnit _).hom, tRUnit_nat,
    Mor.seq_assoc _ (M.into ..), M.into_reel, Mor.seq_assoc]

lemma mul_input (p q : Pkt (M.N i) Grade)
    (g : (M.bench i).Arr (tUnit _) (M.wire i q)) :
    ∃ f : Mat (M.R i) (M.bench i).A p (p.mul q),
      M.fire i f =
        (M.bench i).F.map (tRUnit _).inv ≫ₐ
        (M.bench i).A.wl _ g ≫ₐ (M.bench i).F.map (M.mult i p q) := by
  obtain ⟨d,v⟩ := M.reel_unit i (M.rewinds_extend i p _)
  let s := (M.liftCap i g).seq (M.release i q)
  have hs : (M.bench i).F.map (M.cap i _) ≫ₐ M.fire i s = g := by
    unfold s
    rw [M.fire_seq, ← Mor.seq_assoc, M.cap_liftCap, Mor.seq_assoc, M.cap_release,
      Mor.seq_aid]
  refine ⟨(d.hom _ _).seq (s.wl p), ?_⟩
  rw [M.fire_seq, M.fire_eq_reel]
  have eq : (M.reel i d).hom = (tRUnit _).inv ≫ₐ M.extend i p (tUnit _) := by simp [v]
  rw [eq, AF.map_seq, Mor.seq_assoc, extend, AF.map_seq, Mor.seq_assoc, ← M.mult_wl,
    ← Mor.seq_assoc ((M.bench i).F.map (_ ◁ₐ _)), ← Active.wl_passive,
    ← Active.wl_seq, hs]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
