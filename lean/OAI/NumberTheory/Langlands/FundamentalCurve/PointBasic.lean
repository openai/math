module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Generic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Basic point API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X Y Z : R.C}

namespace Point

variable (x : Point R)

theorem read : IsReading x :=
  ⟨x.rep.D, inferInstance, x.rep.F, len x.rep.D, x.rep.rightExact, funext x.len_rep⟩

theorem probe : IsProbe x 1 where
  read := x.read
  bundle B _ := (x.apply_bundle B).trans (one_mul _).symm

@[simp] theorem zero : x 0 = 0 := x.read.zero

@[simp] theorem unit : x (tUnit R.C) = 1 := x.probe.unit

@[simp] theorem bip (X Y : R.C) : x (bip X Y) = x X + x Y := x.read.bip X Y

theorem iso (e : IsoA X Y) : x X = x Y := x.read.iso e

theorem epic_le {p : Mor X Y} (hp : p.Epic) : x Y ≤ x X := x.read.epic_le hp

theorem short_le {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    x Y ≤ x X + x Z := x.read.short_le h

@[simp] theorem tensor (X Y : R.C) : x (X ⊗ₒ Y) = x X * x Y := by
  simp only [← x.len_rep]
  rw [← (len _).iso (x.rep.F.mul X Y)]
  exact TensorMeasured.len_tObj ..

theorem spectator : Spectator x := by
  intro X B _
  rw [tensor, x.apply_bundle B]

theorem rk_le (X : R.C) : R.rk X ≤ x X := by
  simpa using x.probe.rk_le X

theorem generic_le : generic R ≤ x := x.rk_le

theorem IsGeneric.torsion {x : Point R} (hx : x.IsGeneric) (X : R.C) [IsTorsion X] :
    x X = 0 := (hx X).trans (IsTorsion.rk_eq X)

theorem arrow_eq (f : Mor X Y) : x.arrow f = rkArrow x f := rfl

theorem arrow_add {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) (hg : g.Epic) :
    x.arrow f + x Z = x Y :=
  x.read.rk_add h hg

theorem arrow_nonneg (f : Mor X Y) : 0 ≤ x.arrow f := x.read.rk_nonneg f
theorem arrow_le_src (f : Mor X Y) : x.arrow f ≤ x X := x.read.rk_le_src f
theorem arrow_le_tgt (f : Mor X Y) : x.arrow f ≤ x Y := x.read.rk_le_tgt f

theorem arrow_incl (U : Sb X) : x.arrow U.incl = x X - x U.quot :=
  x.read.rk_incl _

@[fun_prop] theorem continuous_arrow (f : Mor X Y) : Continuous fun x : Point R => x.arrow f :=
  (continuous_apply Y).sub (continuous_apply _)

theorem arrow_wr (f : Mor X Y) (Z : R.C) : x.arrow (f ▷ₐ Z) = x.arrow f * x Z := by
  refine (x.read.rk_precomp (R.rightExact_right Z) f).symm.trans ?_
  change x (Y ⊗ₒ Z) - x (_ ⊗ₒ Z) = _
  rw [tensor, tensor, arrow, sub_mul]

theorem arrow_wl (Z : R.C) (f : Mor X Y) : x.arrow (Z ◁ₐ f) = x Z * x.arrow f := by
  refine (x.read.rk_precomp (R.rightExact_left Z) f).symm.trans ?_
  exact (congrArg₂ _ (x.tensor ..) (x.tensor ..)).trans (mul_sub ..).symm

end Point

namespace PointFunctor

variable (P : PointFunctor R)

theorem rk_map (f : Mor X Y) : (len P.D).rk (P.F.map f) = P.point.arrow f :=
  (len _).rk_map_right P.rightExact f

theorem monic_iff (f : Mor X Y) :
    (P.F.map f).Monic ↔ P.point.arrow f = P.point X := by
  rw [← P.rk_map]; exact (len_faithful _).monic_iff

theorem epic_iff (f : Mor X Y) :
    (P.F.map f).Epic ↔ P.point.arrow f = P.point Y := by
  rw [← P.rk_map]; exact (len_faithful _).epic_iff

theorem map_eq_zero_iff (f : Mor X Y) :
    P.F.map f = 0 ↔ P.point.arrow f = 0 := by
  rw [← P.rk_map]; exact (len_faithful _).rk_eq_zero.symm

theorem short [IsBundle X] [IsBundle Y] [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) : ShortExactA (P.F.map f) (P.F.map g) :=
  (len _).faithful_map_short (len_faithful _) P.rightExact h (P.point.probe.add h)

end PointFunctor

theorem Point.rk_map_rep (x : Point R) (f : Mor X Y) :
    (len x.rep.D).rk (x.rep.F.map f) = x.arrow f :=
  (x.rep.rk_map f).trans (congrArg (fun y : Point R => y.arrow f) x.rep_point)

end OAI.NumberTheory.Langlands.FundamentalCurve
