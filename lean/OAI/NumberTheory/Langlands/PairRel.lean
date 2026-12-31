module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing
public import OAI.NumberTheory.Langlands.RelChange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AF

/-!
# Compatibility of padding and relation transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section

variable {C D : Ac} [Abel C] [Abel D] {F G : AF C D}
    {X X' X'' Y Y' Y'' : C}

theorem RelA.byEnds_twice (r : RelA X Y) (f : Mor X X') (g : Mor Y Y')
    (f' : Mor X' X'') (g' : Mor Y' Y'') :
    (r.byEnds f g).byEnds f' g' = r.byEnds (f ≫ₐ f') (g ≫ₐ g') := by
  simp only [byEnds, RelA.seq_asRel, flip_seq, RelA.seq_assoc]

theorem AF.Exact.relMap_byEnds (h : F.Exact) (r : RelA X Y)
    (f : Mor X X') (g : Mor Y Y') :
    F.relMap (r.byEnds f g) = (F.relMap r).byEnds (F.map f) (F.map g) := by
  simp only [RelA.byEnds, h.relMap_seq, AF.relMap_flip, AF.relMap_asRel]

theorem AI.relMap_byEnds (i : AI F G) (r : RelA X Y) :
    (F.relMap r).byEnds (i.app X).hom (i.app Y).hom = G.relMap r := by
  rw [RelA.byEnds, RelA.flip_asRel, i.relMap_natural, ← RelA.seq_assoc,
    ← RelA.seq_asRel, IsoA.inv_hom, RelA.aid_asRel, RelA.refl_seq]

end


namespace ArithmeticIntersections.Arith.AddMap.Pairing

open CategoryTheory.Langlands

variable {R S : Arith} {W : Ac} [Tensor W]
    {F : TFun W R.B} {G : TFun W S.B}
    {m n k : AddMap R S} {M : m.Mover F G} {K : k.Mover F G}
    (p : Pairing M n K)

theorem right {X X' : R.G} (Y : R.G) (r : RelA X X') :
    (k.g.relMap ((tRight Y).relMap r)).byEnds
      (p.split X Y).hom (p.split X' Y).hom =
      (tRight (n.g Y)).relMap (m.g.relMap r) := by
  let i : AI ((tRight Y).seq k.g) (m.g.seq (tRight (n.g Y))) :=
    ⟨fun X => p.split X Y, fun f => p.nat f Y⟩
  rw [← (tRight_exact Y).seq_relMap, ← m.exactG.seq_relMap]
  exact i.relMap_byEnds r

theorem rot (A : R.Bundle) (B : R.Bundle) (P : W)
    (r : let X := A.gen ⊗ₒ (F.bundle P).gen; RelA X X)
    (s : let X := (A.gen ⊗ₒ B.gen) ⊗ₒ (F.bundle P).gen; RelA X X)
    (hrs : s.byEnds (tSwapRight ..).hom (tSwapRight ..).hom = (tRight B.gen).relMap r) :
    let i := (p.split A.gen B.gen).hom ▷ₐ (G.bundle P).gen ≫ₐ (tSwapRight ..).hom
    (K.rotate (A.tensor B) (A.tensor B) P P s).byEnds i i =
      (tRight (n.g B.gen)).relMap (M.rotate A A P P r) := by
  intro i
  change ((k.g.relMap s).byEnds (K.gen (A.tensor B) P) (K.gen (A.tensor B) P)).byEnds i i =
    (tRight _).relMap ((m.g.relMap r).byEnds (M.gen A P) (M.gen A P))
  unfold i
  have hs := p.swap A.gen B.gen P
  rw [p.left.gen] at hs
  rw [RelA.byEnds_twice, ← p.total.gen]
  erw [hs]
  rw [← RelA.byEnds_twice, ← k.exactG.relMap_byEnds, hrs,
    ← RelA.byEnds_twice, p.right, (tRight_exact _).relMap_byEnds]
  rfl

end ArithmeticIntersections.Arith.AddMap.Pairing
end OAI.NumberTheory.Langlands
