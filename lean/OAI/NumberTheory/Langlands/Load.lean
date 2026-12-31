module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Loading charges

Out of integral prices, one tests displacement and cost bounds on
pure objects in the zero heart. Thus if luff payload cells are
slight, all transports via them have small displacement. If they
are priced proportional to rank then one even has mass control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Price
open _root_.CategoryTheory

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F : C ⥤ D} (e : TriCat.Exact F)
include e

theorem mass_bound_of_heart {r : ℝ} (p)
    (h : ∀ X : P.heart p, Q.mass (F.obj X.1) ≤ r * P.mass X.1) :
    ∀ X, Q.mass (F.obj X) ≤ r * P.mass X := by
  refine P.heart_induction p h ?_ ?_
  · intro X Y s
    rw [mass_susp _ s, mass_susp _ (s.map e)]
  · intro _ _ _ _ k u l
    rw [mass_split _ k, mul_add]
    exact (mass_triangle _ (k.ext.map e)).trans (add_le_add u l)

theorem IsIntegral.strict_of_heart (i : P.IsIntegral) {d : ℝ}
    (h : ∀ X : P.heart (-1/2), Q.Ioc (-d) d (F.obj X.1)) :
    P.Strict Q F d where
  high p X t := by
    refine P.by_high (R := fun Y => Q.High (p-d) (F.obj Y)) (-1/2) (⌊p⌋+1) ?_
      (fun _ z => Q.high_zero _ (e.isZero z))
      (fun _ _ _ _ k => Q.high_ext (k.ext.map e))
      ((i.high_iff (k := ⌊p⌋) (by push_cast; linarith) (by push_cast; linarith)).mpr
        (i.high_floor.mp t))
    intro n hn Y Z a
    have r : (⌊p⌋:ℝ) + 1 ≤ n := by exact_mod_cast hn
    exact Q.high_iso (Q.high_mono ((Q.high_shift_int n).mpr (h Y).1)
      (by linarith [Int.lt_floor_add_one p])) ((e.shift _ _).some.symm ≪≫ F.mapIso a)
  low p X t := by
    refine P.by_low (R := fun Y => Q.Low (p+d) (F.obj Y)) (-1/2) (⌊p⌋+1) ?_
      (fun _ z => Q.low_zero _ (e.isZero z))
      (fun _ _ _ _ k => Q.low_ext (k.ext.map e))
      ((i.low_iff (k := ⌊p⌋) (by push_cast; linarith) (by push_cast; linarith)).mpr
        (i.low_floor.mp t))
    intro n hn Y Z a
    have r : (n:ℝ) ≤ ⌊p⌋ := by exact_mod_cast (show n ≤ ⌊p⌋ by omega)
    exact Q.low_iso (Q.low_mono ((Q.low_shift_int n).mpr (h Y).2)
      (by linarith [Int.floor_le p])) ((e.shift _ _).some.symm ≪≫ F.mapIso a)

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Stock

open _root_.CategoryTheory DG

variable [Db.Law] {K : Ac} [Tensor K] {S : Store} (W : Stock K S) [W.Sound]

theorem hit_heart (Y : (Db.price W.C).heart (-1/2)) :
    ∃ X, Nonempty (W.wearing X ≅ Y.1) := by
  obtain ⟨_, ⟨i⟩⟩ := Db.lifts_unit Y
  obtain ⟨X, ⟨j⟩⟩ := W.hit_wire _
  exact ⟨X, ⟨j ≪≫ i⟩⟩

theorem rank_le_mass (X) : W.rank X ≤ (Db.price W.C).mass (W.wearing X) := by
  refine le_trans ?_ ((Db.price W.C).norm_Z_le_mass _)
  rw [W.wearing_Z, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

variable {D : TriCat.{0}} {P : Price D} {F : (Db W.C).triCat.Obj ⥤ D}
    (e : TriCat.Exact (C := (Db W.C).triCat) F)
include e

theorem strict_wearing {d} (h : ∀ X, P.Ioc (-d) d (F.obj (W.wearing X))) :
    (Db.price W.C).Strict P F d := by
  refine (Db.integral W.C).strict_of_heart e fun Y => ?_
  obtain ⟨X, ⟨i⟩⟩ := W.hit_heart Y
  exact ⟨P.high_iso (h X).1 (F.mapIso i), P.low_iso (h X).2 (F.mapIso i)⟩

theorem mass_wearing {r} (hr : 0 ≤ r)
    (h : ∀ X, P.mass (F.obj (W.wearing X)) ≤ r * W.rank X) :
    ∀ Y, P.mass (F.obj Y) ≤ r * (Db.price W.C).mass Y := by
  refine Price.mass_bound_of_heart e (-1/2) fun Y => ?_
  obtain ⟨X, ⟨i⟩⟩ := W.hit_heart Y
  rw [← P.mass_iso (F.mapIso i), ← (Db.price W.C).mass_iso i]
  exact (h X).trans (mul_le_mul_of_nonneg_left (W.rank_le_mass X) hr)

end OAI.NumberTheory.Langlands.Stock

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable [Db.Law]

namespace Luff.Tight

variable {l : Luff z F L} (h : l.Tight A) {w : F → ℂ}
include h

theorem strict_of_cells {d} (b : ∀ X, (A.price w).Ioc (-d) d (l.load A X)) :
    (Db.price x.E).Strict (A.price w) (l.send A).h d :=
  x.Ws.strict_wearing (l.send A).exact fun X =>
    ⟨Cuts.high_iso _ (b X).1 (h.grip X).symm, Cuts.low_iso _ (b X).2 (h.grip X).symm⟩

theorem strict {d} (b : A.Slight w d l.v) :
    (Db.price x.E).Strict (A.price w) (l.send A).h d :=
  h.strict_of_cells fun _ => b _

theorem strict_mk {d} (b : A.Slight w d l.v) :
    (Db.price x.E).Strict (A.price w) (DMap.mk (l.send A)).h d :=
  (h.strict b).of_iso (DMap.hMk _).symm

theorem mass_of_cells {r} (hr : 0 ≤ r)
    (b : ∀ X, (A.price w).mass (l.load A X) ≤ r * x.Ws.rank X) :
    ∀ Y, (A.price w).mass ((l.send A).ob Y) ≤ r * (Db.price x.E).mass Y :=
  x.Ws.mass_wearing (l.send A).exact hr fun X => ((A.price w).mass_iso (h.grip X)).trans_le (b X)

theorem bounded_of_cells
    (inc : ∀ X (a b), (A.price w).Ioc a b (A.cell l.v l.V) →
      (A.price w).Ioc a b (l.load A X))
    (cost : ∀ X, (A.price w).mass (l.load A X) =
      x.Ws.rank X * (A.price w).mass (A.cell l.v l.V)) :
    (Db.price x.E).MapBounded (A.price w) (l.send A).h where
  phase := by
    obtain ⟨a, b, m, n⟩ := (A.price w).bounded (A.cell l.v l.V)
    refine ⟨max (-a) b, (h.strict_of_cells (fun X => inc X _ _ ?_)).sends⟩
    exact ⟨Cuts.high_mono _ m (neg_le.mp (le_max_left _ _)),
      Cuts.low_mono _ n (le_max_right _ _)⟩
  mass := ⟨_, h.mass_of_cells ((A.price w).mass_nonneg _)
    (fun X => ((cost X).trans (mul_comm ..)).le)⟩

end Luff.Tight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
