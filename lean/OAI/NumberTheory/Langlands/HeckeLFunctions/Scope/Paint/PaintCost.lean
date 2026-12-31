module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Pole price for a painted scope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  (P : S.Paint R) {X Y Z : C}

theorem graph (f : S.A X Y) :
    P.chip (S.graph f) = P.F.genGraph (P.arr f) :=
  P.shift.graph f

theorem hue_graph (f : S.A X Y) :
    P.hue (S.graph f) = ((P.bundle X).bip (P.bundle Y)).d (P.arr f).graph := by
  rw [hue, P.graph, AF.genGraph_pull]
  refine Eq.trans (Bundle.d_map_iso _ ((P.bundle X).bip (P.bundle Y))
    (R.obj.iso (P.F.bipIso X Y)) _).symm ?_
  exact congrArg _ ((R.gen.iso (P.F.bipIso X Y)).hom_isIso.epic.push_pull _)

namespace Gray
variable {P} (h : P.Gray)
include h

lemma deg (X) : (P.form X).deg = 0 := (Bundle.deg_form _).trans (h _)

theorem pole (f : S.A X Y) :
    (P.form X).pole (P.form Y) (P.arr f) = P.cost f := by
  rw [cost, P.hue_graph, Form.pole, h.deg, EReal.coe_zero, zero_sub]
  rw [form, form, Bundle.bip_form, Bundle.d_form]

theorem match_engine {k : Type} [Field k] (k₀ : Scalars C k) {b : S.Beam}
    (hb : P.Match b) : (P.engine k₀ b).Valid where
  rank f := P.rank f
  scalar := P.scalar k₀
  pole {_ _ f} hf :=
    (h.pole f).trans ((hb _).symm.trans (ENNReal.ofReal_toReal hf).symm)
  deg := h.deg

theorem cost_map (f : Mor X Y) : P.cost (S.i.map f) = 0 := by
  erw [← h.pole, P.map, Form.pole_eq_zero]
  exact (Bundle.integral_form ..).mpr ⟨_,rfl⟩

theorem cost_seq (f : S.A X Y) (g : S.A Y Z) :
    P.cost (f ≫ₐ g) ≤ P.cost f + P.cost g := by
  erw [← h.pole, ← h.pole, ← h.pole, arr, P.eval.map_seq]
  exact Form.pole_seq ..

end Gray

open Filter Topology

theorem cost_lsc [R.Coherent] {f : ℕ → S.A X Y} {g : S.A X Y} (U : Ultrafilter ℕ)
    (hf : Tendsto (fun n => S.graph (f n)) U (𝓝 (S.graph g))) :
    P.cost g ≤ limUnder U (fun n => P.cost (f n)) := by
  let w n := P.hue (S.graph (f n))
  have ht : Tendsto w U (𝓝 (limUnder U w)) := (U.map w).le_nhds_lim
  have ht' : Tendsto (fun n => P.cost (f n)) U (𝓝 (-limUnder U w).toENNReal) :=
    EReal.continuous_toENNReal.continuousAt.tendsto.comp ht.neg
  rw [ht'.limUnder_eq]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr ?_)
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  apply le_of_tendsto ht
  have hu := upperSemicontinuousAt_iff.mp
    (upperSemicontinuous_iff.mp (Coherent.usc (P.bundle _)) (P.chip (S.graph g))) c hc
  have hi : Isometry (P.chip (X := bip X Y)) := isometry_iff_dist_eq.mpr P.emb.dist_app
  exact (((hi.continuous.tendsto _).comp hf).eventually hu).mono fun n hn => hn.le

abbrev mul (X Y) : IsoA ((P.bundle X).gen ⊗ₒ (P.bundle Y).gen)
    (P.bundle (X ⊗ₒ Y)).gen :=
  P.eval.mul (S.i X) (S.i Y)

theorem mul_eq (X Y) : P.mul X Y = R.gen.iso (P.F.mul X Y) :=
  IsoA.ext (Mor.aid_seq (R.gen.map (P.F.mul X Y).hom))

theorem integral_mul (X Y) :
    ((P.form X).tensor (P.form Y)).Integral (P.form (X ⊗ₒ Y)) (P.mul X Y).hom := by
  rw [form, form, Bundle.tensor_form, P.mul_eq]
  exact (Bundle.integral_form ..).mpr ⟨_,rfl⟩

theorem integral_mul_symm (X Y) :
    (P.form (X ⊗ₒ Y)).Integral ((P.form X).tensor (P.form Y)) (P.mul X Y).inv := by
  unfold form
  rw [Bundle.tensor_form, P.mul_eq]
  exact (Bundle.integral_form ..).mpr ⟨_,rfl⟩

private theorem mirror {X Y X' Y' : R.G} {A : Form X} {B : Form Y}
    {A' : Form X'} {B' : Form Y'} (u : IsoA X X') (v : IsoA Y Y')
    (hu : A.Integral A' u.hom) (hv : B.Integral B' v.hom)
    (hu' : A'.Integral A u.inv) (hv' : B'.Integral B v.inv)
    {f : Mor X Y} {g : Mor X' Y'} (h : f ≫ₐ v.hom = u.hom ≫ₐ g) :
    A'.pole B' g = A.pole B f := by
  apply le_antisymm
  · simpa only [h, IsoA.inv_hom_seq] using Form.pole_comp_le hu' f hv
  · have hp := Form.pole_comp_le hu g hv'
    rwa [← Mor.seq_assoc, ← h, Mor.seq_assoc, v.hom_inv, Mor.seq_aid] at hp

theorem Gray.whisker {P : S.Paint R} (h : P.Gray) (f : S.A X Y) (Z) :
    P.cost (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z) =
      ((P.form X).tensor (P.form Z)).pole ((P.form Y).tensor (P.form Z))
        (P.arr f ▷ₐ (P.bundle Z).gen) := by
  rw [← h.pole]
  exact mirror _ _ (P.integral_mul X Z) (P.integral_mul Y Z)
    (P.integral_mul_symm X Z) (P.integral_mul_symm Y Z)
    (P.eval.mul_nat_right f (S.i Z))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint
