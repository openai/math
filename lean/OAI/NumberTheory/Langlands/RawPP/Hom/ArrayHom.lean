module

public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

open ArithmeticIntersections.Packet

variable {S T : RawPP Mat} (f : S.Hom T) {a b : Mat}

@[simp] theorem app_cols (b) (p : S.pred a) : f (S.cols b p) = T.cols b (f p) := by
  simp [cols, app_finset_inf]

@[simp] theorem app_rows (a) (q : S.pred b) : f (S.rows a q) = T.rows a (f q) := by
  simp [rows, app_finset_inf]

@[simp] theorem app_rect (p : S.pred a) (q : S.pred b) :
    f (S.rect p q) = T.rect (f p) (f q) := by simp [rect]

@[simp] theorem app_corect (p : S.pred a) (q : S.pred b) :
    f (S.corect p q) = T.corect (f p) (f q) := by simp [corect]

end OAI.NumberTheory.Langlands.RawPP.Hom
