module

public import OAI.NumberTheory.Langlands.StrictPoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Observing tensor rank at points
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}

private theorem spec_tensor (P : PointFunctor R)
    (hf : A.StrictAt B P.point f) (hg : C.StrictAt D P.point g) :
    (A.tensor C).obsRank (B.tensor D) P.point (f ⊗ₐ g) =
      A.obsRank B P.point f * C.obsRank D P.point g := by
  rw [← P.specRank hf, ← P.specRank hg,
    ← P.specRank (P.point.spectator.strict_tensor P.point.read hf hg),
    ← (len _).rk_epic_seq (P.F.mul A.obj C.obj).hom_epic, ← P.specTensor hf hg,
    (len _).rk_seq_monic _ (P.F.mul ..).hom_monic,rk_tensor_map]

public theorem obs_tensor (x : Point R)
    (hf : A.StrictAt B x f) (hg : C.StrictAt D x g) :
    (A.tensor C).obsRank (B.tensor D) x (f ⊗ₐ g) = A.obsRank B x f * C.obsRank D x g := by
  revert hf hg
  rw [← x.rep_point]
  exact spec_tensor x.rep


public theorem obs_tgt (x : Point R) (A B : R.Bundle) (f) :
    A.obsRank B x f = (len _).rk (x.rep.F.map (A.tgt B f)) := by
  rw [x.rk_map_rep, Bundle.obsRank, Point.arrow,A.range_tgt]


public theorem obs_tensor_le (x : Point R) (hf : A.Rat B f) (hg : C.Rat D g) :
    A.obsRank B x f * C.obsRank D x g ≤ (A.tensor C).obsRank (B.tensor D) x (f ⊗ₐ g) := by
  obtain ⟨i,-,h⟩ := (hf.tensor hg).factors (hf.roof.tensor hg.roof)
  rw [obs_tgt,obs_tgt,obs_tgt,← rk_tensor_map,
    ← (len _).rk_seq_monic _ (x.rep.F.mul ..).hom_monic,x.rep.F.mul_nat,
    (len _).rk_epic_seq (x.rep.F.mul ..).hom_epic, ← h,AF.map_seq]
  exact (len _).rk_seq_le_right ..

public theorem obs_post_le (x : Point R) {i : IsoA B.gen C.gen} (hf : A.Rat B f)
    (hi : B.Fits C i) {j} (e : f ≫ₐ i.hom = j) :
    A.obsRank B x f ≤ A.obsRank C x j := by
  subst j
  have p : B.Rat C i.hom := by rw [← hi.map_lift_hom]; exact B.rat_map C _
  obtain ⟨z,-,h⟩ := (hf.seq p).factors (hf.roof.seq
    (by rw [← hi.map_lift_hom,Bundle.roof_map_iff]))
  rw [obs_tgt,obs_tgt, ← (len _).rk_seq_monic _ (x.rep.F.iso hi.lift).hom_monic]
  erw [← AF.map_seq, ← h, AF.map_seq]
  exact (len _).rk_seq_le_right ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
