module

public import OAI.NumberTheory.Langlands.Port.PortPP

/-! # Normalized array rank under passive extension -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Packet
open scoped Ac

variable {R : Arith} {a : Mat}

namespace ArithmeticIntersections.Arith

open CategoryTheory.Langlands

theorem len_gen_iso {X Y : R.B} (e : IsoA X Y) (x : R.gen.pp.pred X) :
    R.gen.rankPP.len (R.gen.pp.map e.hom x) = R.gen.rankPP.len x :=
  (len R.G).sb_push_monic (R.gen.iso e).hom_monic x

theorem len_gen_cyl {X : R.B} (Z : R.B) (x : R.gen.pp.pred X) :
    R.gen.rankPP.len (R.genTensor.cyl Z x) = R.gen.rankPP.len x * Bundle.rank Z := by
  rw [R.genTensor_cyl]
  change Sb (R.gen X) at x
  change (len R.G).rk ((tRight (R.gen Z)).map x.incl) = _
  rw [(len R.G).rk_monic ((tRight_exact _).map_monic x.incl_monic)]
  exact R.rank_tensor x.obj (R.gen Z)

end ArithmeticIntersections.Arith

namespace Port

variable {A B : R.Bundle}

theorem arrayRank_mk (Z : R.B) (e : IsoA (A.inB ⊗ₒ Z) B.inB)
    (x : A.arrayPP.pred a) :
    B.arrayRank ((mk Z e).arrayPP x) = A.arrayRank x * Arith.Bundle.rank Z :=
  (Arith.len_gen_iso (Mat.liftRight A.arrays B.arrays e a)
    (R.genTensor.cyl Z x)).trans (Arith.len_gen_cyl Z (X := A.arrays a) x)

theorem arrayLen_arrayPP (p : Port A.inB B.inB) (h : 0 < B.rank)
    (x : A.arrayPP.pred a) : B.arrayLen (p.arrayPP x) = A.arrayLen x := by
  induction p with | mk Z e =>
  have he : B.rank = A.rank * Arith.Bundle.rank Z :=
    (R.rank_iso (R.gen.iso e).symm).trans (R.rank_tensor A.gen (R.gen Z))
  change B.arrayRank _ / B.rank = A.arrayRank x / A.rank
  rw [he] at h ⊢
  rw [arrayRank_mk, mul_div_mul_right _ _ (right_ne_zero_of_mul h.ne')]

end Port
end OAI.NumberTheory.Langlands
