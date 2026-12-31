module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormalize
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTravel
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicRead
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
public import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Traveling frames read the return test

At the normalized vertices take frames obtained by the same scalar shift
as the lattice. These give `Polygon.Read`: in particular each residue
inclusion matrix is a polygon arrow at zero.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {A R B : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing B]
  {z : A} {t : Rˣ} {π : A →+* B}

namespace Inverts
variable {ι : Type}

lemma of_unit (e : algebraMap A R z = t) : Inverts z (ι → R) := by
  have h : (fun x : ι → R => z • x) = (fun x => t • x) :=
    funext fun x => funext fun i => by
      change z • x i = t.val * x i
      rw [Algebra.smul_def,e]
  unfold Inverts
  rw [h]
  exact MulAction.bijective t

lemma vec_of_unit (h : Inverts z (ι → R)) (e : algebraMap A R z = t)
    (j) (x : ι → R) :
    h.vec j x = (t^j).val • x := by
  have u (x : ι → R) : h.vec 1 x = t.val • x := by
    rw [vec_one]; exact funext fun i => by
      change z • x i = t.val * x i
      rw [Algebra.smul_def,e]
  induction j using Int.induction_on with
  | zero => simp [vec_zero]
  | succ i ih =>
    rw [add_comm,vec_add,u,ih,zpow_add,zpow_one,Units.val_mul,mul_smul]
  | pred i ih =>
    apply (h.vec 1).injective
    rw [← vec_add,add_sub_cancel,ih,u,← mul_smul,← Units.val_mul,← zpow_one_add,add_sub_cancel]

variable [Fintype ι] [DecidableEq ι] {a b : (Matrix ι ι R)ˣ}
open scoped Matrix

lemma span_shift_berth (h : Inverts z (ι → R)) (e : algebraMap A R z = t) (j : ℤ)
    (eq : b.val = (t^j).val • a.val) :
    Columns.span A b = h.shift j (Columns.span A a) := by
  have f x : Columns.build A b x = h.vec j (Columns.build A a x) := by
    rw [h.vec_of_unit e,Columns.build_apply,Columns.build_apply,eq,Matrix.smul_mulVec]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, ⟨x,rfl⟩,(f x).symm⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,f x⟩

end Inverts

variable {n : ℕ} {E : Type} {w : List (Step n E)}
open Mosaic

namespace Polygon

/-- Gauges traveling through integral vertex factors. -/
def Route (t : Rˣ) (x : Input w A) (g : Fin (w.length+1) → Gauge n E R) : Prop :=
  Travel t (x.map (algebraMap A R)) g

def quay (A : Type) [CommRing A] [Algebra A R]
    (g : Fin (w.length+1) → Gauge n E R) :
    Placements w (Submodule A (Fin n → R)) :=
  fun v e => Columns.span A (g v e)

variable (b : Polygon w)

def pier (t : Rˣ) (g : Fin (w.length+1) → Gauge n E R) (v : b.Vertex) :
    (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.map (algebraMap R _).toMonoidHom (t ^ (-b.power v)) * g (b.vertex v) b.factor

variable {x : Input w A} {g : Fin (w.length+1) → Gauge n E R}

lemma pier_val (v : b.Vertex) :
    (b.pier t g v).val = (t ^ (-b.power v)).val • (g (b.vertex v) b.factor).val :=
  (Algebra.smul_def ..).symm

namespace Route
variable (H : Leg z π) (inj : Function.Injective (algebraMap A R)) (e : algebraMap A R z = t)
variable (r : Route t x g)


include H inj e r in
lemma follows : Follows z π (quay A g) := by
  refine ⟨fun v f => Coset.rank inj (Coset.mk A (g v)) f,fun i f => ?_⟩
  have m : (w.get i).Modifies t (Coset.mk A (g i.castSucc)) (Coset.mk A (g i.succ)) :=
    ⟨_,Coset.mk_mul_map _ (x i), congrArg _ (r i).symm⟩
  unfold Step.At
  split
  · subst f
    split
    · exact m.down inj H e.symm ‹_›
    · exact m.rev.down inj H e.symm (by rw [Step.rev_down]; cases he : (w.get i).down; rfl; contradiction)
  · exact m.off (Ne.symm ‹_›)

lemma pier_span (v : b.Vertex) :
    Columns.span A (b.pier t g v) = b.normPath (Inverts.of_unit e) (quay A g) v :=
  (Inverts.of_unit e).span_shift_berth e _ (b.pier_val v)

include e r in
lemma across (i : b.Edge) :
    (b.pier t g i.castSucc).val * (algebraMap A R).mapMatrix (b.arrow z x i) =
      (b.pier t g i.succ).val := by
  rw [b.map_arrow,e,pier_val,pier_val,smul_mul_assoc,b.travel_arrow r,
    ← mul_smul,← Units.val_mul,← zpow_add,power_succ,sub_eq_add_neg,neg_add,neg_neg]


def port (r : Route t x g) (H : Leg z π) (inj : Function.Injective (algebraMap A R))
    (e : algebraMap A R z = t) :
    b.Read (b.normPath (Inverts.of_unit e) (quay A g)) π (x.map π) where
  anti := ((r.follows H inj e).normPath H _ _).anti
  frame v := (piMapSL (fun _ => π.toSemilinearMap)).comp
    (Columns.coords inj (pier_span b e v)).toLinearMap
  bc v := (IsBC.piMap (fun _ => IsBC.ringHom π)).comp (IsBC.equiv _)
  arrow i u hu := by
    have hu' := ((r.follows H inj e).normPath H (Inverts.of_unit e) b).anti
      (Fin.castSucc_lt_succ (i := i)).le hu
    have eq : (b.arrow z x i).mulVec (Columns.coords inj (pier_span b e _) ⟨u,hu⟩) =
        Columns.coords inj (pier_span b e _) ⟨u,hu'⟩ := by
      apply Columns.build_injective _ (b.pier t g i.castSucc) inj
      rw [← Columns.build_change (r.across b e i), Columns.build_coords, Columns.build_coords]
    rw [← H.zero,← b.map_arrow]
    change ((π.mapMatrix (b.arrow z x i)).mulVec (π ∘ _)) = π ∘ _
    refine Eq.trans ?_ (congrArg (π ∘ ·) eq)
    exact (funext (π.map_mulVec _ _)).symm

include r H inj
lemma returns_iff (a : Mosaic w) :
    a.Returns (Inverts.of_unit e) (quay A g) ↔ ∀ b : a.Block, b.val.test 0 (x.map π) = 0 := by
  rw [Mosaic.returns_iff_le H (r.follows H inj e)]
  rw [Subtype.forall]
  exact forall₂_congr (fun b _ => ((r.port b H inj e).test_zero H).symm)

lemma boundaries_iff (a : Mosaic w) :
    a.Boundaries (Inverts.of_unit e) (quay A g 0) (quay A g) ↔
      ∀ b : a.Block, b.val.test 0 (x.map π) = 0 := by
  rw [← r.returns_iff H inj e]
  exact ⟨Boundaries.returns,fun h => h.boundaries (r.follows H inj e) rfl⟩

end Polygon.Route
end OAI.NumberTheory.Langlands.LatticeModifications

