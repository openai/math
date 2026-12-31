module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Yoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Sled
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Idlers
import OAI.CategoryTheory.Langlands.TensorInterchange

/-! # Amplification through a conveyor -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open CategoryTheory.Langlands
open PIT Supply
open scoped Ac

section
variable {N : Bench} {p : Lamp N}
variable {X E Y F Z K L R T : N.N}

private theorem exchange (br : p.Bright) (u : p.Cut X) :
    (p.eval.map (tInterchange X E Y F).hom).push (p.wr (p.wr u E) (Y ⊗ₒ F)) =
      p.wr (p.wr u Y) (E ⊗ₒ F) := by
  let i := (tAssoc E Y F).symm.trans
    (((tBraid E Y).tensor (.refl F)).trans (tAssoc ..))
  change (p.eval.map ((tAssoc ..).hom ≫ₐ X ◁ₐ i.hom ≫ₐ (tAssoc ..).inv)).push _ = _
  rw [AF.map_seq,AF.map_seq,Mor.seq_push,Mor.seq_push,br.wr_assoc,amplify_rekey br,
    ←br.wr_assoc, ←Mor.seq_push, ←AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_push]

private theorem loop (br : p.Bright) (u : p.Cut X)
    (sx : Mor (X ⊗ₒ E) L) (sy : IsoA (Y ⊗ₒ F) R) (sz : Mor (Z ⊗ₒ K) T)
    (f : Mor (L ⊗ₒ R) T) (m : Mor (X ⊗ₒ Y) Z) (i : IsoA (E ⊗ₒ F) K)
    (eq : sx ⊗ₐ sy.hom ≫ₐ f =
      (tInterchange ..).hom ≫ₐ m ⊗ₐ i.hom ≫ₐ sz) :
    (p.eval.map f).push (p.wr ((p.eval.map sx).push (p.wr u E)) R) =
      (p.eval.map sz).push (p.wr ((p.eval.map m).push (p.wr u Y)) K) := by
  rw [amplify_push br, ←amplify_rekey br _ sy, ←Mor.seq_push, ←AF.map_seq,
    ←Mor.seq_push, ←AF.map_seq, ←Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid,
    eq, AF.map_seq, Mor.seq_push, exchange br,
    amplify_push br, ←amplify_rekey br _ i]
  simp only [←Mor.seq_push, ←AF.map_seq]
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

end

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I} (x y : Atom (M.N i) Grade)

private theorem stage {a b c : Tokens} (cat : CatWords a b c)
    (ha : deg a = x.g) (hb : deg b = y.g) (hc : deg c = (x.mul y).g) :
    (M.R i).swing x ha ⊗ₐ (M.R i).swing y hb ≫ₐ (M.R i).knot x y =
      (tInterchange ..).hom ≫ₐ
      (M.book i).mul a b c ▷ₐ (x.aux ⊗ₒ y.aux) ≫ₐ
      (M.R i).swing (x.mul y) hc := by
  rw [M.book_mul_cast _ _ _ _ cat.add]
  exact (M.R i).swing_knot x y ha hb hc

private theorem deck {a b c : Tokens} (rev : Bool) (cat : CatWords a b c)
    (ha : deg a = x.g) (hb : deg b = y.g) (hc : deg c = (buckle x y rev).g) :
    ∃ k : IsoA (x.aux ⊗ₒ y.aux) (buckle x y rev).aux,
    (M.R i).swing x ha ⊗ₐ (M.R i).swing y hb ≫ₐ belt x y rev =
      (tInterchange ..).hom ≫ₐ
      (M.book i).mul a b c ⊗ₐ k.hom ≫ₐ
      (M.R i).swing (buckle x y rev) hc := by
  cases rev
  · exact ⟨.refl _, stage x y cat ha hb hc⟩
  · refine ⟨tBraid x.aux y.aux,?_⟩
    simp only [belt,buckle]
    erw [←Mor.seq_assoc, tBraid_nat, Mor.seq_assoc, stage y x cat.symm hb ha hc,
      ←Mor.seq_assoc, ←tInterchange_braid, Mor.seq_assoc, ←Mor.seq_assoc (_ ⊗ₐ _),
      tMap_seq_tMap, Mor.seq_aid, ←M.book_braid_of_cat i cat]
    rfl

theorem conveyor (rev : Bool) (br : (p i).Bright)
    (Q : Plate p) (z : Entry M i) (d : Disjoint z.a z.b)
    (ha : deg z.a = x.g) (hb : deg z.b = y.g) (hc : deg z.crowd = (buckle x y rev).g) :
    ((p i).eval.map (belt x y rev)).push ((p i).wr (Q.atom i x z.receipt) (M.base i y)) =
      z.offer Q (buckle x y rev) hc := by
  obtain ⟨k,e⟩ := deck x y rev ⟨d,rfl⟩ ha hb hc
  rw [swing_atom Q _ _ ha]
  exact loop br _ _ ((M.R i).swing_iso y hb).iso _ _ _ k e

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
