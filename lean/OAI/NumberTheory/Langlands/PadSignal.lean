module

public import OAI.NumberTheory.Langlands.PairRel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PadShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! Pairing in bundle coordinates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

theorem RelA.byEnds_aid {C : Ac} [Abel C] {X Y : C} (r : RelA X Y) :
    r.byEnds (aid _) (aid _) = r := by
  rw [byEnds, aid_asRel, aid_asRel, flip_refl, seq_refl, refl_seq]

namespace ArithmeticIntersections.Arith.AddMap

open CategoryTheory.Langlands

variable {R S : Arith} {W : Ac} [Tensor W]

/-- Padded signal at the padded object with spectator P. -/
def padSignal (A B P : R.Bundle)
    (r : RelA (A.tensor P).gen (A.tensor P).gen) :
    RelA ((A.tensor B).tensor P).gen ((A.tensor B).tensor P).gen :=
  ((tRight B.gen).relMap r).byEnds (tSwapRight ..).hom (tSwapRight ..).hom

namespace Pairing

variable {F : TFun W R.B} {G : TFun W S.B}
    {m n k : AddMap R S} {M : m.Mover F G} {K : k.Mover F G}
    (p : Pairing M n K)

theorem splits (A B : R.Bundle) :
    ∃ i : IsoA (k.bundle (A.tensor B)).inB ((m.bundle A).tensor (n.bundle B)).inB,
      S.gen.iso i = p.split A.gen B.gen := by
  apply (S.reframe_genForm_eq_iff _).mp
  have h := p.form A.form B.form
  rw [Bundle.tensor_form, k.form_bundle, m.form_bundle, n.form_bundle,
    Bundle.tensor_form] at h
  exact h

def iso (A B : R.Bundle) := (p.splits A B).choose

theorem map_iso (A B : R.Bundle) :
    S.gen.map (p.iso A B).hom = (p.split A.gen B.gen).hom :=
  congrArg IsoA.hom (p.splits A B).choose_spec

def over (A B : R.Bundle) (P : W) :
    IsoA ((k.bundle (A.tensor B)).inB ⊗ₒ G P)
      (((m.bundle A).inB ⊗ₒ G P) ⊗ₒ (n.bundle B).inB) :=
  ((p.iso A B).tensor (.refl _)).trans (tSwapRight ..)

theorem map_over (A B : R.Bundle) (P : W) :
    S.gen.map (p.over A B P).hom =
      (p.split A.gen B.gen).hom ▷ₐ (G.bundle P).gen ≫ₐ (tSwapRight ..).hom := by
  rw [over, IsoA.trans_hom, S.gen.map_seq]
  have h1 := Bundle.map_tensor (k.bundle (A.tensor B)) (G.bundle P)
    ((m.bundle A).tensor (n.bundle B)) (G.bundle P) (p.iso A B).hom (aid _)
  rw [Bundle.map_aid] at h1
  erw [← p.map_iso A B]
  exact congrArg₂ Mor.seq h1
    ((m.bundle A).map_tSwapRight_hom (n.bundle B) (G.bundle P))

theorem pad (A B : R.Bundle) (P : W)
    (r : let X := (A.tensor (F.bundle P)).gen; RelA X X) :
    (K.rotate (A.tensor B) (A.tensor B) P P (padSignal A B (F.bundle P) r)).byEnds
      (S.gen.map (p.over A B P).hom) (S.gen.map (p.over A B P).hom) =
      (tRight (n.bundle B).gen).relMap (M.rotate A A P P r) := by
  rw [map_over]
  exact p.rot _ _ _ r _ (by rw [padSignal, RelA.byEnds_twice, tSwapRight_invol]; exact RelA.byEnds_aid _)

end Pairing
end ArithmeticIntersections.Arith.AddMap
end OAI.NumberTheory.Langlands
