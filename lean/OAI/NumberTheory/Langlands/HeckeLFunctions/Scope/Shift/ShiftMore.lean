module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder

/-!
# Shifts: evaluation as a tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift

open scoped Ac

variable {C : Ac.{0}} [Tensor C]
  {S T V : Scope C} (h : S.Shift T) {X X' Y Y' : C}

theorem arr_inj {f g : S.A X Y} : h.arr f = h.arr g ↔ f = g := by
  rw [← T.graph_inj, ← h.graph, ← h.graph, h.e.app_inj, S.graph_inj]

theorem rank (f : S.A X Y) : T.rank (h.arr f) = S.rank f := by
  rw [T.rank_eq, S.rank_eq, ← h.e.rk_app (S.push ..)]
  change _ = rk (h.cut _)
  rw [h.push]; unfold cut; rw [h.e.app_top]

theorem id_arr (f : S.A X Y) : (id S).arr f = f :=
  S.graph_inj.mp ((id S).graph f).symm

theorem seq_arr (k : T.Shift V) (f : S.A X Y) :
    (h.seq k).arr f = k.arr (h.arr f) := by
  rw [← V.graph_inj, ← k.graph, ← h.graph, ← (h.seq k).graph]
  rfl

theorem whisker (f : S.A X X') (Y : C) :
    h.arr (X := X ⊗ₒ Y) (Y := X' ⊗ₒ Y) (f ▷ₐ S.i Y) = h.arr f ▷ₐ T.i Y := by
  apply T.graph_inj.mp
  rw [← h.graph, S.graph_whisker]
  refine Eq.trans ?_ (T.graph_whisker (h.arr f) Y).symm
  rw [← h.graph]; unfold cut; rw [h.e.app_map, h.e.app_cyl]

/-- Shifted structural maps. -/
lemma arr_lift {f : S.A X Y} {g : T.A X Y} {u : Mor X Y}
    (hf : S.i.map u = f) (hg : T.i.map u = g) : h.arr f = g := by
  subst f g
  exact h.arr_map _

lemma braid (X Y : C) :
    h.arr (X := X ⊗ₒ Y) (Y := Y ⊗ₒ X) (tBraid (S.i X) (S.i Y)).hom =
      (tBraid (T.i X) (T.i Y)).hom :=
  h.arr_lift (congrArg IsoA.hom (S.i_braid X Y)) (congrArg IsoA.hom (T.i_braid X Y))

private lemma factor (f : Mor X X') (g : Mor Y Y') :
    f ⊗ₐ g = f ▷ₐ Y ≫ₐ (tBraid X' Y).hom ≫ₐ
      g ▷ₐ X' ≫ₐ (tBraid Y' X').hom := by
  rw [tBraid_nat, ← Mor.seq_assoc (tBraid ..).hom, tSymmetry, Mor.aid_seq,
    ← tMap_seq, Mor.aid_seq, Mor.seq_aid]

lemma seq_lift {f : S.A X Y} {g : S.A Y X'} {f' g'}
    (hf : h.arr f = f') (hg : h.arr g = g') :
    h.arr (f ≫ₐ g) = f' ≫ₐ g' := by rw [h.arr_seq, hf, hg]

theorem tensor (f : S.A X X') (g : S.A Y Y') :
    h.arr (X := X ⊗ₒ Y) (Y := X' ⊗ₒ Y') (f ⊗ₐ g) = h.arr f ⊗ₐ h.arr g := by
  rw [factor f g, factor (h.arr f) (h.arr g)]
  exact h.seq_lift (h.whisker f Y) (h.seq_lift (h.braid X' Y)
    (h.seq_lift (h.whisker g X') (h.braid Y' X')))

def apply (f : S.A X Y) : Mor (T.F X) (T.F Y) := T.val (h.arr f)

private lemma applies {f : S.A X Y} {u : Mor X Y}
    (hf : S.i.map u = f) : h.apply f = T.F.map u := by
  subst f
  exact congrArg T.val (h.arr_map _)

/-- Evaluation in the target realization. -/
@[implicit_reducible]
def eval : TFun S.cat T.D where
  obj X := T.F X
  map := h.apply
  map_seq f g := h.functor.map_seq f g
  map_add f g := h.functor.map_add f g
  map_aid X := h.arr_aid X
  mul X Y := T.F.mul X Y
  unit := T.F.unit
  mul_nat f g := by
    refine (T.F.mul_tm (h.apply f) (h.apply g)).symm.trans ?_
    apply congrArg (_ ≫ₐ ·)
    exact ((congrArg T.val (h.tensor f g)).trans (T.val_tensor ..)).symm
  assoc X Y Z := by
    refine Eq.trans ?_ (T.F.assoc X Y Z)
    apply congrArg (_ ≫ₐ ·)
    apply congrArg (_ ≫ₐ ·)
    exact h.applies (congrArg IsoA.hom (S.i_assoc X Y Z))
  braid X Y := by
    refine Eq.trans ?_ (T.F.braid X Y)
    apply congrArg (_ ≫ₐ ·)
    exact h.applies (congrArg IsoA.hom (S.i_braid X Y))
  runit X := by
    refine Eq.trans ?_ (T.F.runit X)
    apply congrArg (_ ≫ₐ ·)
    apply congrArg (_ ≫ₐ ·)
    exact h.applies (congrArg IsoA.hom (S.i_right X))
  lunit X := by
    refine Eq.trans ?_ (T.F.lunit X)
    apply congrArg (_ ≫ₐ ·)
    apply congrArg (_ ≫ₐ ·)
    exact h.applies (congrArg IsoA.hom (S.i_left X))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift
