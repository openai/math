module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Screening an infinite grid through finite ones -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Filter ED Space
open scoped Ac

/-- Exhaustion of G by subgroups. -/
structure GridScreen {I : Type} (U : UFrame I) (G : Type) [AddCommGroup G] where
  H : I → AddSubgroup G
  [finite : ∀ i, Finite (H i)]
  member : ∀ x, ∀ᶠ i in U.f, x ∈ H i

attribute [instance] GridScreen.finite

namespace GridScreen

variable {I : Type} {U : UFrame I} {G d : Type} [AddCommGroup G] (s : GridScreen U G)

def castIn (i : I) (u : d → G) : d → s.H i := by
  classical exact fun j => if h : u j ∈ s.H i then ⟨u j, h⟩ else 0

lemma cast_zero (i : I) : s.castIn i (0 : d → G) = 0 := by
  ext
  simp [castIn]

def points (i : I) : (d → s.H i) →+ (d → G) where
  toFun p := fun j => p j
  map_zero' := rfl
  map_add' _ _ := rfl

lemma injective (i : I) : Function.Injective (s.points (d := d) i) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

lemma points_cast [Finite d] (u : d → G) : ∀ᶠ i in U.f, s.points i (s.castIn i u) = u := by
  filter_upwards [eventually_all.mpr (fun j => s.member (u j))] with i hi
  funext j; simp [points, castIn, hi]

variable {C : I → Ac.{0}} [Serre.Available.{0}] [∀ i, Abel (C i)] [∀ i, Space (C i)]
    [∀ i, Tensor (C i)] [∀ i, SpaceTensor (C i)]
    {P : ULPlan U C} [P.full.UnitClosed] [P.full.MulClosed] [P.Monoidal]
    {X : P.cat} (a : ∀ i, Grid (d → s.H i) (X.rep i))

/-- Limit marks, by restriction of weights. -/
def mark : ((d → G) → K0) →ₐ[K0] Mor X X where
  toFun f := P.map X X fun i => (a i).mark (f ∘ s.points i)
  map_one' := by
    change _ = aid _
    rw [← P.map_aid]
    exact P.map_congr _ _ fun i => (a i).mark_apply_one
  map_zero' := by
    rw [← P.map_zero]
    exact P.map_congr _ _ fun i => map_zero (a i).mark
  map_add' f g := by
    rw [← P.map_add]
    exact P.map_congr _ _ fun i => map_add (a i).mark _ _
  map_mul' f g := by
    rw [Mor.mul_def, ← P.map_seq]
    exact P.map_congr _ _ fun i => map_mul (a i).mark _ _
  commutes' x := by
    rw [algebraMap_apply, scalar_cat]
    exact P.map_congr _ _ fun i => (a i).mark_const x

variable [Finite d]

/-- Limit grid. -/
def grid : Grid (d → G) X where
  mark := s.mark a
  shift u := P.map X X (fun i => (a i).shift (s.castIn i u))
  shift_zero := by simp [cast_zero]
  shift_shift u v := by
    rw [← P.map_seq]
    apply P.map_congr_ae
    filter_upwards [s.points_cast u, s.points_cast v, s.points_cast (u + v)] with i hu hv huv
    rw [Grid.shift_shift]
    congr 1
    exact s.injective i (by rw [map_add, hu, hv, huv])
  shift_mark u f := by
    simp only [mark, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← P.map_seq, ← P.map_seq]
    apply P.map_congr_ae
    filter_upwards [s.points_cast u] with i hu
    rw [Grid.shift_mark]
    congr 2
    funext p; simp only [Function.comp_apply, map_add, hu]

lemma grid_move (u f) :
    (s.grid a).move u f =
      P.map X X (fun i => (a i).move (s.castIn i u) (f ∘ s.points i)) :=
  (P.map_seq ..).symm

end GridScreen

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
