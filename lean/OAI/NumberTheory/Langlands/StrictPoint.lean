module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Specialization functor on strict arrows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.PointFunctor

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (P : PointFunctor R)
variable {A B C D : R.Bundle} {f : Mor A.gen B.gen}

/-- Specialized arrow when strict. -/
def specArrow (A B : R.Bundle) : Mor A.gen B.gen → Mor (P.F A.obj) (P.F B.obj) :=
  P.watch.sp A B

theorem specRoof (hf : A.StrictAt B P.point f) {X} {u : Mor X A.obj} {v : Mor X B.obj}
    (h : A.Roof B f u v) : P.F.map u ≫ₐ P.specArrow A B f = P.F.map v :=
  P.watch.roof_sp hf h

theorem specTensor {g : Mor C.gen D.gen}
    (hf : A.StrictAt B P.point f) (hg : C.StrictAt D P.point g) :
    P.specArrow A B f ⊗ₐ P.specArrow C D g ≫ₐ (P.F.mul ..).hom =
      (P.F.mul ..).hom ≫ₐ P.specArrow (A.tensor C) (B.tensor D) (f ⊗ₐ g) := by
  have ef : (P.F.map (A.src B f)).IsIso := P.watch.src_iso hf
  have eg : (P.F.map (C.src D g)).IsIso := P.watch.src_iso hg
  have e : (P.F.map (A.src B f) ⊗ₐ P.F.map (C.src D g)).Epic :=
    (ef.iso.tensor eg.iso).hom_epic
  apply e.cancel.mp
  rw [← Mor.seq_assoc, tMap_seq_tMap,
    P.specRoof hf hf.rat.roof, P.specRoof hg hg.rat.roof, P.F.mul_nat]
  rw [← Mor.seq_assoc _ (P.F.mul ..).hom, P.F.mul_nat, Mor.seq_assoc]
  rw [P.specRoof (P.point.spectator.strict_tensor P.point.read hf hg)
    (hf.rat.roof.tensor hg.rat.roof)]

theorem specMap (A B : R.Bundle) (i : Mor A.obj B.obj) :
    P.specArrow A B (A.map B i) = P.F.map i := P.watch.sp_map i

theorem specStructural (i : Mor A.obj B.obj) (h : A.map B i = f) :
    P.specArrow A B f = P.F.map i := h ▸ P.specMap A B i

theorem wide_strict (A B : R.Bundle)
    (f : @Mor R.StrictCat A B) :
    A.StrictAt B P.point f.1 :=
  (show A.Strict B f.1 from f.2).strictAt P.point

/-- Specialization as tensor functor on strict arrows. -/
def specFun : TFun R.StrictCat P.D where
  obj A := P.F (Bundle.obj A)
  map {A B} f := P.specArrow A B f.1
  map_aid A := P.watch.sp_aid _
  map_seq {A B C} f g := P.watch.sp_seq (P.wide_strict A B f) (P.wide_strict B C g)
  map_add {A B} f g := P.watch.sp_add (P.wide_strict A B f) (P.wide_strict A B g)
  mul A B := P.F.mul _ _
  unit := P.F.unit
  mul_nat f g := P.specTensor (P.wide_strict _ _ f) (P.wide_strict _ _ g)
  assoc A B C := by
    erw [P.specStructural _ (Bundle.map_tAssoc_hom A B C)]
    exact P.F.assoc (Bundle.obj A) (Bundle.obj B) (Bundle.obj C)
  braid A B := by
    erw [P.specStructural _ (Bundle.map_tBraid_hom A B)]
    exact P.F.braid (Bundle.obj A) (Bundle.obj B)
  lunit A := by
    erw [P.specStructural _ (Bundle.map_tLUnit_hom A)]
    exact P.F.lunit (Bundle.obj A)
  runit A := by
    erw [P.specStructural _ (Bundle.map_tRUnit_hom A)]
    exact P.F.runit (Bundle.obj A)

theorem specSeq {g} (hf : A.StrictAt B P.point f) (hg : B.StrictAt C P.point g) :
    P.specArrow A C (f ≫ₐ g) = P.specArrow A B f ≫ₐ P.specArrow B C g :=
  P.watch.sp_seq hf hg

theorem specAdd {g} (hf : A.StrictAt B P.point f) (hg : A.StrictAt B P.point g) :
    P.specArrow A B (f + g) = P.specArrow A B f + P.specArrow A B g :=
  P.watch.sp_add hf hg

theorem specRank (hf : A.StrictAt B P.point f) :
    (len _).rk (P.specArrow A B f) = A.obsRank B P.point f :=
  P.watch.rank_sp hf

theorem specAid (A : R.Bundle) : P.specArrow A A (aid _) = aid _ :=
  P.watch.sp_aid _

def specIso {e : IsoA A.gen B.gen} (h : A.StrictIso B e) :
    IsoA (P.F A.obj) (P.F B.obj) where
  hom := P.specArrow A B e.hom
  inv := P.specArrow B A e.inv
  hom_inv := by rw [← P.specSeq (h.hom.strictAt _) (h.inv.strictAt _), e.hom_inv, specAid]
  inv_hom := by rw [← P.specSeq (h.inv.strictAt _) (h.hom.strictAt _), e.inv_hom, specAid]

theorem specFun_map (A B : R.Bundle) (f : @Mor R.StrictCat A B) :
    P.specFun.map f = P.specArrow A B f.1 := rfl

theorem specEpic (hf : A.StrictAt B P.point f) :
    (P.specArrow A B f).Epic ↔ A.obsRank B P.point f = B.rank := by
  rw [(len_faithful _).epic_iff, P.specRank hf, P.rank_bundle, B.rank_eq_rk]

theorem specMono (hf : A.StrictAt B P.point f) :
    (P.specArrow A B f).Monic ↔ A.obsRank B P.point f = A.rank := by
  rw [(len_faithful _).monic_iff, P.specRank hf, P.rank_bundle, A.rank_eq_rk]

end OAI.NumberTheory.Langlands.FundamentalCurve.PointFunctor

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Strict

open FundamentalCurve
open scoped Ac

variable {R : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem exists_iso_of_rank (h : A.Strict B f) (r : A.rank = B.rank)
    (full : ∀ x : Point R, A.obsRank B x f = B.rank) :
    ∃ e, A.StrictIso B e ∧ e.hom = f := by
  have t := (Point.obsRank_generic h.rat).symm.trans (full _)
  have i : f.IsIso := (len_faithful _).isIso_iff.mpr ⟨t.trans r.symm, t⟩
  exact ⟨i.iso, h.strictIso full, rfl⟩

theorem exists_iso_of_spec (h : A.Strict B f)
    (full : ∀ x : Point R, (x.rep.specArrow A B f).IsIso) :
    ∃ e, A.StrictIso B e ∧ e.hom = f := by
  have both (x : Point R) := Mor.isIso_iff.mp (full x)
  simp_rw [PointFunctor.specMono _ (h.strictAt _), PointFunctor.specEpic _ (h.strictAt _),
    Point.rep_point] at both
  obtain ⟨a,b⟩ := both (.generic R)
  exact h.exists_iso_of_rank (a.symm.trans b) fun x => (both x).2
