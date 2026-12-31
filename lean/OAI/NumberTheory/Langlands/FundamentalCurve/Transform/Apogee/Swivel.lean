module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Plate

/-! # Manipulating coefficient maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

section
variable {R S : Arith} {C : Ac} [Tensor C] {F : TFun C R.B} {F' : TFun C S.B}

abbrev tip (F : TFun C R.B) (A : R.Bundle) :=
  F.toAF.seq (tRight (A : R.B))

@[implicit_reducible]
def carry (m : BasedTMap F F') {A B} (x : m.Plate A B) :
    BasedAddMap (tip F A) (tip F' B) where
  toAddMap := m.toAddMap
  iso := {
    app X := isoObj ((m.frame X).tensor x).i
    natural f := ((m.frame_arrow f).tensor x.id).c
  }

theorem carry_cut (m : BasedTMap F F') {A B} (x : m.Plate A B) {X : C}
    (p : ((F.bundle X).tensor A).Cut) :
    (carry m x).cut p = ((m.frame X).tensor x).cut p := rfl

def twist (F : TFun C R.B) {A B : R.Bundle} (i : IsoA A.obj B.obj) :
    AI (tip F A) (tip F B) where
  app X := isoObj ((tLeft (F.bundle X).obj).iso i)
  natural f := by
    change ((R.obj.map (F.map f)) ▷ₐ _) ≫ₐ (_ ◁ₐ i.hom) =
      (_ ◁ₐ i.hom) ≫ₐ ((R.obj.map (F.map f)) ▷ₐ _)
    rw [wr_seq_wl, wl_seq_wr]


variable {A B : R.Bundle} (m : BasedAddMap F'.toAF (tip F A)) (i : IsoA A.obj B.obj)

@[implicit_reducible]
def swivel : BasedAddMap F'.toAF (tip F B) where
  toAddMap := m.toAddMap
  iso := m.iso.trans (twist F i)

theorem swivel_cut {X : C} (p : (F'.bundle X).Cut) :
    (swivel m i).cut p =
      (((F.bundle X).tensor A).map ((F.bundle X).tensor B) (_ ◁ₐ i.hom)).push (m.cut p) := by
  have h : ((swivel m i).giso X).hom =
      (m.giso X).hom ≫ₐ R.gen.map ((twist F i).app X).hom :=
    R.gen.map_seq ..
  unfold BasedAddMap.cut
  rw [h, Mor.seq_push]
  rfl

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
