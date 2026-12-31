module

public import OAI.NumberTheory.Langlands.GradeSeq
public import OAI.NumberTheory.Langlands.GradingCutMap
public import OAI.NumberTheory.Langlands.GradingUniform
public import OAI.NumberTheory.Langlands.GradeSys.Assembly
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Grading and markers in limiting windows

Here we have exact subdivisions `WidthDiv`. Composition of two gradings agrees,
after reindexing, with one grading.

A full patch (negligible loss of rank) turns the assembly map into a lattice
homomorphism after passage to the limit. Grading commutes with assembly whenever
both windows are full, since the microscopic inequality always goes one way
and in limit ranks agree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

variable {I : Type*} {U : UFrame I} {w v u : I → PosReal}

namespace GradeSeq

variable (X : GradeSeq U)

/-- Grading map with uniform slots for layers. -/
def gradeMap (D : WidthDiv U w v) :
    CutSeq.Map (X.win w) ((X.win v).power D.batch) :=
  .ofExact
    (fun i => (X.sys i).uGrade (v i) (D.n i))
    (D.eventually_eq.mono (fun i h => ((X.sys i).uGradeMono h).monotone))
    (D.eventually_eq.mono (fun i h => (X.sys i).rk_uGrade h))
    (D.eventually_eq.mono (fun i h => ((X.sys i).uGradeMono h).map_top))

/-- Limiting grading map. -/
def gradeMono (D : WidthDiv U w v) :
    RankMono (X.win w).lat ((X.win v).power D.batch).lat :=
  (X.gradeMap D).map

@[simp] theorem gradeMono_scale (D : WidthDiv U w v) :
    (X.gradeMono D).scale = 1 := rfl

theorem gradeMono_lim (D : WidthDiv U w v) (x : (X.win w).Sec) :
    X.gradeMono D ((X.win w).lim x) =
      ((X.win v).power D.batch).lim
        (fun i => (X.sys i).uGrade (v i) (D.n i) (x i)) :=
  (X.gradeMap D).map_lim x

end GradeSeq

namespace WidthDiv

/-- Composed subdivision, with multiplicity the product in that order. -/
def thenDo (D : WidthDiv U w v) (E : WidthDiv U v u) : WidthDiv U w u where
  n i := D.n i * E.n i
  eventually_eq := (D.eventually_eq.and E.eventually_eq).mono (fun _ h => WidthEq.comp h.1 h.2)

/-- Trivial subdivision. -/
def refl (U : UFrame I) (w : I → PosReal) : WidthDiv U w w where
  n _ := 1
  eventually_eq := .of_forall (fun _ => WidthEq.refl _)

/-- Number of layers diverges. -/
def Long (D : WidthDiv U w v) : Prop := Tendsto (fun i => (D.n i : ℕ)) U.f atTop

theorem Long.thenDo_left {D : WidthDiv U w v} (hd : D.Long) (E : WidthDiv U v u) :
    (D.thenDo E).Long :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (E.n i).pos) hd

theorem Long.thenDo_right {E : WidthDiv U v u} (he : E.Long) (D : WidthDiv U w v) :
    (D.thenDo E).Long :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (D.n i).pos) he

theorem eventually_n_eq (D D' : WidthDiv U w v) : D.n =ᶠ[U.f] D'.n := by
  filter_upwards [D.eventually_eq, D'.eventually_eq] with i h h'
  exact Subtype.ext (Nat.cast_injective
    (mul_right_cancel₀ (v i).property.ne' (h.symm.trans h')))

theorem long_iff (D D' : WidthDiv U w v) : D.Long ↔ D'.Long :=
  tendsto_congr' ((D.eventually_n_eq D').mono (fun _ hi => congrArg Subtype.val hi))

end WidthDiv

namespace Shares

theorem avg_prod (n m : ℕ+) (f : Fin (n * m : ℕ+) → ℝ) :
    (uniform (n * m)).avg f =
      (uniform n).avg (fun i => (uniform m).avg (fun j => f (finProdFinEquiv (i,j)))) := by
  change _ = (uniform n).avg (fun i : Fin n =>
    (uniform m).avg (fun j : Fin m => f (finProdFinEquiv (i,j))))
  simp only [avg_uniform]
  have h : (∑ i, f i) = ∑ i : Fin n, ∑ j : Fin m, f (finProdFinEquiv (i,j)) := by
    exact ((finProdFinEquiv (m := n) (n := m)).sum_comp f).symm.trans (Fintype.sum_prod_type _)
  rw [h, ← Finset.mul_sum, PNat.mul_coe, Nat.cast_mul, mul_inv, mul_assoc]

/-- Layer index in a flattened product. Arbitrary fallback on mismatched sizes. -/
def prodIndex (n m k : ℕ+) (i : Fin n) (j : Fin m) : Fin k :=
  if h : k = n * m then h.symm ▸ (finProdFinEquiv (i, j) : Fin (n * m : ℕ+))
  else ⟨0, k.pos⟩

theorem prodIndex_eq (n m : ℕ+) (i : Fin n) (j : Fin m) :
    prodIndex n m (n * m) i j = finProdFinEquiv (i, j) := by
  rw [prodIndex, dite_eq_left rfl]
  rfl

/-- Reindex in two layers. -/
def splitPower (n m k : ℕ+) {L : Type*} (x : (uniform k).Power L) :
    (uniform n).Power ((uniform m).Power L) :=
  (uniform n).vec (fun i => (uniform m).vec (fun j => (x (prodIndex n m k i j)).val))

theorem rk_splitPower {n m k : ℕ+} {L : Type*} [Lattice L] [Ranked L]
    (h : k = n * m) (x : (uniform k).Power L) :
    rk (splitPower n m k x) = rk x := by
  subst k
  rw [rk_power_power, rk_power _ x]
  simp only [splitPower, vec_val]
  rw [show prodIndex n m (n * m) = fun i j => finProdFinEquiv (i,j) from
    funext (fun i => funext (prodIndex_eq n m i))]
  exact (avg_prod n m (fun i => rk (x i).val)).symm

end Shares

namespace CutSeq

variable (X : CutSeq U)
  (D : WidthDiv U w v) (E : WidthDiv U v u) (K : WidthDiv U w u)

/-- Arrange a long list into a two-dimensional array. We phrase this with a choice
`K` of subdivision with the same end widths, not necessarily `D.thenDo E`:
the two agree a.e. and this avoids transports in diagrams. -/
def splitMap :
    Map (X.power K.batch) ((X.power E.batch).power D.batch) :=
  .ofExact
    (fun i => Shares.splitPower (D.n i) (E.n i) (K.n i))
    (.of_forall (fun _ _ _ h _ _ => h _))
    ((K.eventually_n_eq (D.thenDo E)).mono (fun _ h => Shares.rk_splitPower h))
    (.of_forall (fun _ => rfl))

theorem isHom_splitMap : (X.splitMap D E K).IsHom :=
  Map.isHom_of_sup _ (.of_forall (fun _ _ _ => rfl))

theorem split_repeat (x : X.lat) :
    (X.splitMap D E K).map (X.repeatHom K.batch x) =
      (X.power E.batch).repeatHom D.batch (X.repeatHom E.batch x) := by
  obtain ⟨x, rfl⟩ := X.lim_surjective x
  rw [repeatHom_lim, Map.map_lim, repeatHom_lim, repeatHom_lim]
  rfl

end CutSeq

theorem GradeSys.split_uGrade (S : GradeSys)
    {w v u : PosReal} {n m k : ℕ+} (h : WidthEq w v n) (h' : WidthEq v u m)
    (hk : k = n * m) (x : S.win w) :
    Shares.splitPower n m k (S.uGrade u k x) =
      (Shares.uniform n).vec (fun i => S.uGrade u m (S.uGrade v n x i).val) := by
  subst k
  refine funext (fun i => Weight.ext (funext (fun j => Weight.ext ?_)))
  change (S.uGrade u (n * m) x (Shares.prodIndex n m (n * m) i j)).val = _
  exact (congrArg (fun a : Fin (n * m : ℕ+) => (S.uGrade u (n * m) x a).val)
    (Shares.prodIndex_eq n m i j)).trans (S.uGrade_comp h h' x i j)

namespace GradeSeq

variable (X : GradeSeq U)

theorem split_grade (D : WidthDiv U w v) (E : WidthDiv U v u)
    (K : WidthDiv U w u) (x : (X.win w).lat) :
    ((X.win u).splitMap D E K).map (X.gradeMono K x) =
      ((X.gradeMap E).power D.batch).map (X.gradeMono D x) := by
  obtain ⟨x, rfl⟩ := (X.win w).lim_surjective x
  rw [gradeMono_lim, gradeMono_lim, CutSeq.Map.map_lim, CutSeq.Map.map_lim]
  apply RankLimit.congr
  filter_upwards [D.eventually_eq, E.eventually_eq, K.eventually_n_eq (D.thenDo E)]
    with i hd he hk
  exact (X.sys i).split_uGrade hd he hk (x i)

theorem gradeMono_refl (w : I → PosReal) (x : (X.win w).lat) :
    X.gradeMono (.refl U w) x =
      (X.win w).repeatHom (WidthDiv.refl U w).batch x := by
  obtain ⟨x, rfl⟩ := (X.win w).lim_surjective x
  rw [gradeMono_lim, CutSeq.repeatHom_lim]
  apply RankLimit.congr
  exact .of_forall (fun i => funext (fun a =>
    Weight.ext ((X.sys i).val_uGrade_one (x i) a)))

variable {X} {Y : GradeSeq U}

namespace Hom

variable (H : X.Hom Y)

/-- Plain copy. -/
def copyMap (w : I → PosReal) : CutSeq.Map (X.win w) (Y.win w) :=
  .ofExact
    (fun i => (H.atIndex i).copy (w i))
    (.of_forall (fun i => ((H.atIndex i).copy (w i)).monotone))
    (.of_forall (fun i => (H.atIndex i).rk_copy))
    (.of_forall (fun _ => map_top _))

theorem isHom_copyMap (w : I → PosReal) : (H.copyMap w).IsHom :=
  CutSeq.Map.isHom_of_sup _ (.of_forall (fun i x y =>
    show (H.atIndex i).copy (w i) (x ⊔ y) = _ from map_sup _ x y))

/-- Limiting plain copy. -/
def copyHom (w : I → PosReal) : RankHom (X.win w).lat (Y.win w).lat :=
  (H.copyMap w).hom (H.isHom_copyMap w)

@[simp] theorem copyHom_scale (w : I → PosReal) : (H.copyHom w).scale = 1 := rfl

theorem copyHom_lim (x : (X.win w).Sec) :
    H.copyHom w ((X.win w).lim x) =
      (Y.win w).lim (fun i => (H.atIndex i).copy (w i) (x i)) :=
  (H.copyMap w).map_lim x

theorem grade_copy (D : WidthDiv U w v) (x : (X.win w).lat) :
    Y.gradeMono D (H.copyHom w x) =
      ((H.copyMap v).power D.batch).map (X.gradeMono D x) := by
  obtain ⟨x, rfl⟩ := (X.win w).lim_surjective x
  rw [copyHom_lim, gradeMono_lim, gradeMono_lim, CutSeq.Map.map_lim]
  apply RankLimit.congr
  exact D.eventually_eq.mono (fun i h =>
    funext (fun a => Weight.ext ((H.atIndex i).layer_copy (WidthEq.fits h a) (x i))))

end Hom

namespace Patch

variable {H : X.Hom Y} {B : Batch U} (P : Patch H B)

theorem rk_lim_assemble (hp : P.Full w) (x : ((X.win w).power B).Sec) :
    rk ((Y.win w).lim fun i => (P.atIndex i).assemble (w i) (x i)) =
      rk (((X.win w).power B).lim x) := by
  have hm : Tendsto (fun i => (X.sys i).mass) U.f (nhds (X.win w).mass) :=
    (X.win w).tendsto_mass.congr (fun i => (X.sys i).rk_top (w i))
  symm
  refine CutSeq.Map.rk_lims_eq_of_sub ?_
  have he : Tendsto
      (fun i => (P.atIndex i).miss (w i) + ((B.shares i).total - 1) * (X.sys i).mass)
      U.f (nhds 0) := by
    unfold Full at hp
    simpa only [sub_self, zero_mul, add_zero] using hp.add ((B.tendsto_total.sub_const 1).mul hm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun i => sub_nonneg.mpr ((P.atIndex i).rk_assemble_le ..))
    (fun i => (P.atIndex i).loss_assemble_le ..)

/-- Marker assembly at full widths. -/
def assembleMap (hp : P.Full w) :
    CutSeq.Map ((X.win w).power B) (Y.win w) where
  micro i := (P.atIndex i).assemble (w i)
  mono := .of_forall (fun i => (P.atIndex i).assemble_mono _)
  rk_eq := P.rk_lim_assemble hp
  mass_eq := ((X.win w).mass_power B).trans (H.copyMap w).mass_eq

theorem isHom_assembleMap (hp : P.Full w) : (P.assembleMap hp).IsHom :=
  CutSeq.Map.isHom_of_sup _ (.of_forall (fun i => (P.atIndex i).assemble_sup _))

/-- Limiting marker assembly. -/
def assembleHom (hp : P.Full w) :
    RankHom ((X.win w).power B).lat (Y.win w).lat :=
  (P.assembleMap hp).hom (P.isHom_assembleMap hp)

@[simp] theorem assembleHom_scale (hp : P.Full w) : (P.assembleHom hp).scale = 1 := rfl

theorem assembleHom_lim (hp : P.Full w) (x : ((X.win w).power B).Sec) :
    P.assembleHom hp (((X.win w).power B).lim x) =
      (Y.win w).lim (fun i => (P.atIndex i).assemble (w i) (x i)) :=
  (P.assembleMap hp).map_lim x

theorem assemble_repeat (hp : P.Full w) (x : (X.win w).lat) :
    P.assembleHom hp ((X.win w).repeatHom B x) = H.copyHom w x := by
  have h := ((P.assembleMap hp).comp ((X.win w).diagMap B)).map_eq_of_le
    (H.copyMap w) (.of_forall (fun i => (P.atIndex i).assemble_diag_le _)) x
  rwa [CutSeq.Map.comp_map] at h

theorem grade_assemble (D : WidthDiv U w v) (hw : P.Full w) (hv : P.Full v)
    (x : ((X.win w).power B).lat) :
    Y.gradeMono D (P.assembleHom hw x) =
      ((P.assembleMap hv).power D.batch).map
        (((X.win v).swapMap D.batch B).map
          (((X.gradeMap D).power B).map x)) := by
  have h := ((((P.assembleMap hv).power D.batch).comp
      ((X.win v).swapMap D.batch B)).comp
      ((X.gradeMap D).power B)).map_eq_of_le
    ((Y.gradeMap D).comp (P.assembleMap hw))
    (D.eventually_eq.mono (fun i hi z a =>
      show (P.atIndex i).assemble (v i) _ ≤ _ from
        (P.atIndex i).le_layer_assemble _ z (WidthEq.fits hi a))) x
  rw [CutSeq.Map.comp_map, CutSeq.Map.comp_map, CutSeq.Map.comp_map] at h
  exact h.symm

end Patch

end OAI.NumberTheory.Langlands.GradeSeq
