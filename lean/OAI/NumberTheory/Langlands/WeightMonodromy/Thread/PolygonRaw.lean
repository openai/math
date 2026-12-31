module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Homogeneity
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
import OAI.NumberTheory.Langlands.Bose.Bridge
import OAI.NumberTheory.Langlands.Tensor.BasicOps
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Polygon heater energies

This part is prior even to the model construction. All we need is the
exact fresh sensor price, in fact just for taps with no extra readings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor Filter Topology

variable {K : Type} [Field K]

lemma connector_shift {I} [Fintype I] (D : ℝ) (x y : Sheet Space (I → K)) (r s : ℝ) :
    connect D (x.shift r) (y.shift s) = (connect D x y).shift (r+s) := by
  rw [connect, Sheet.place_shift, Sheet.zipWith_shift_right, Sheet.zipWith_shift_left,
    Sheet.shift_shift]
  rfl

lemma connector_eq {I} [Fintype I] (D : ℝ) (x y : Sheet Space (I → K)) :
    connect D x y = (x * y.place (pt D 0 + ·)).map (fun v => ∑ i, v i) := by
  rw [Sheet.mul_def, Sheet.map_zipWith]
  rfl

namespace Thermal

variable (T : Thermal K) (A : Row Wires)

lemma zero_polygon : T.polygon A 0 = 0 := by
  apply Raw.ext <;> funext i t <;> change
    (labels (0 : Body).base id).shift _ = label 0 id
  all_goals simp [width_zero, labels]

lemma polygon_anchor (P : Body) : (T.polygon A P).Anchored := by
  refine ⟨P.base, .of_forall fun i t => ?_⟩
  apply and_self_iff.mpr
  change ((labels P.base id).shift _).support ⊆ P.base
  rw [Sheet.support_shift]
  exact support_labels _ _

section

variable [FreshWindowAPI]

private lemma connector_base (i : Index) (w : T.Sample i)
    (I : Type) [Fintype I] [Nonempty I] (P Q : Body) (D : ℝ) :
    (T.p i w).cost (connect (I := I) D (labels P.base id) (labels Q.base id)) =
      ↑(meanWidth (P.bridge Q D) * logCard I) := by
  rw [connector_eq]
  simpa [logCard] using FreshWindowAPI.join (T.law i w) (T.side i w) i.b_pos
    (y := fun (_ : Empty) (_ : I) => 0) (q := 2) .empty
    (B := P) (C := Q) (f := 0) (g := 0) (fun j => j.elim) D

variable [SheetAPI]

private lemma price_polygon (P Q : Body) {J} (hJ : 0 < J) (i : Index) (w : T.Sample i) :
    T.price (T.polygon A P) (T.polygon A Q) J i w =
      ↑((logCard (A.Raw i.n) / i.N) *
        ((i.s*J) * (meanWidth (P.bridge Q (i.s*J)) - i.s*J - (P.width + Q.width)/2)) / J) := by
  unfold price polygon Raw.pair
  dsimp only
  rw [connector_shift, (T.law i w).toLaw.sheet.shift, connector_base,
    ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_sub]
  congr 1
  rw [i.cast_N]
  have hs := i.s_pos
  field_simp
  ring

lemma polygon_prices (P Q : Body) {J} (hJ : 0 < J) :
    T.Prices (T.polygon A P) (T.polygon A Q) J (A.rate * P.energy Q / (2 * J)) := by
  simp_rw [Prices, T.price_polygon A _ _ hJ, EReal.tendsto_coe, div_mul_eq_div_div]
  rw [mul_div_assoc]
  exact (((A.tendsto_rate.comp tendsto_n).mul
    ((width_limit P Q).comp (tendsto_s.atTop_mul_const hJ))).div_const J).comp T.tendsto_trial

lemma polygon_good (P : Body) : (T.polygon A P).Good := by
  apply Raw.good_of_prices (T.polygon_anchor A P).supported
  · intro J hJ
    simpa using T.polygon_prices A P P hJ
  · rw [← T.zero_polygon A]
    exact fun _ hJ => ⟨_, T.polygon_prices _ _ _ hJ⟩
  · rw [← T.zero_polygon A]
    exact fun _ hJ => ⟨_, T.polygon_prices _ _ _ hJ⟩

end

theorem polygonRawLaw [SheetAPI] [FreshWindowAPI] : PolygonRawLaw T where
  zero := T.zero_polygon
  good A := T.polygon_good A
  prices A := T.polygon_prices A

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
