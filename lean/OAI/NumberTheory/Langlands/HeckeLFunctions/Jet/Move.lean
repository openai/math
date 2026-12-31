module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device.Box
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.Family

/-!
# Move devices between worlds via compatible based map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve ED Scope

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  {k : Type} [Field k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {X : C} (P : S.Paint R)
  {S' : Scope C} {R' : Arith} (P' : S'.Paint R')
  (j : S.Shift S') (m : BasedTMap P.F P'.F)

theorem bundle_mass (X : C) : R.rank (P.bundle X).gen = S.sys.mass X := by
  rw [P.emb.mass_eq]
  exact (WireSys.mass_ofCategory R.G _).symm

variable {P P' j m} in
theorem Carries.arrow (h : Carries P P' j m)
    {X Y} (f : S.A X Y) :
    m.arrow (P.arr f) = P'.arr (j.arr f) := by
  have a := h (S.graph f)
  rw [P.graph, m.cut_genGraph, j.graph, P'.graph] at a
  exact P'.scope.graph_inj.mp a

variable [Algebra K0 k]

theorem preserves (k₀ : Scalars C k) :
    (ink P k₀).target.Preserves (ink P' k₀).target m.bundleAF where
  linear a X := by
    change m.cT.map (tScalar ((P.F.seq R.objT).mapUnit (k₀ (algebraMap K0 k a))) X.obj)
      = tScalar ((P'.F.seq R'.objT).mapUnit (k₀ (algebraMap K0 k a))) _
    rw [m.cT.map_tScalar, ← TFun.seq_mapUnit,
      TFun.mapUnit_congr (G := P'.F.seq R'.objT) m.cAI]
  exact _ _ _ _ _ h := m.exactC h

variable [Division] {d : Type} [Fintype d] {P P' j m}

namespace Device

variable (m) (a : Device P X d)

omit [Algebra K0 k] in
theorem move_op {W V} (f : Division.Arrow W V) :
    (a.move m).g.op f = m.arrow (a.g.op f) := by
  change ((m.giso X).inv ≫ₐ m.g.map (a.g.e W).inv) ≫ₐ
    _ ≫ₐ m.g.map (a.g.e V).hom ≫ₐ (m.giso X).hom = _
  rw [BasedAddMap.arrow, Gauge.op, AF.map_seq, AF.map_seq]
  simp only [Mor.seq_assoc]
  rw [show R'.gen.map ((a.move m).A.map f) = m.g.map (R.gen.map (a.A.map f))
    from m.bundle_map (a.A W) (a.A V) _]

omit [Algebra K0 k] in
theorem move_rat {W}
    (h : Bundle.Rat (a.A W) (P.bundle X) (a.g.e W).hom) :
    Bundle.Rat ((a.move m).A W) (P'.bundle X) ((a.move m).g.e W).hom :=
  (m.rat h).seq (Bundle.rat_map ..)

omit [Algebra K0 k] in
theorem Wired.move (h : a.Wired) : (a.move m).Wired :=
  fun W => a.move_rat m (h W)

variable {m a}

theorem Mounts.move {q : Key k₀ B S X} {p : Framed k d B}
    (h : a.Mounts q p)
    (hm : Carries P P' j m) : (a.move m).Mounts (q.shift j) p where
  horiz := by
    refine ⟨h.horiz.pencil.post (ink_valid P' k₀).effective (preserves P P' m k₀), ?_⟩
    have hr : R.rank (P.bundle X).gen = R'.rank (P'.bundle X).gen := by
      rw [bundle_mass, bundle_mass, j.e.mass_eq]
    exact lt_of_lt_of_eq h.horiz.pos
      (((R.rank_iso (a.g.e 0)).trans hr).trans (R'.rank_iso ((a.move m).g.e 0)).symm)
  based := (based_iff _).mpr (a.move_rat m ((based_iff _).mp h.based))
  reads f := by
    rw [move_op, h.reads]
    exact hm.arrow _

end Device

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
