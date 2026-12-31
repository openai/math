module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Panel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadConnect
public import OAI.NumberTheory.Langlands.Bose.Same.SameShift
public import OAI.NumberTheory.Langlands.Tensor.BlendOps

/-!
# Single-copy connectors as bills, blends
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

variable {K I J : Type} [Field K]

theorem outer_eq_map_mul (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    outer x y = x.map (fun v p => v p.1) * y.map (fun w p => w p.2) := by
  rw [Sheet.mul_def, Sheet.zipWith_map_left, Sheet.zipWith_map_right]
  rfl

variable [Fintype I]

theorem connect_eq_map (r : ℝ) (x y : Sheet Space (I → K)) :
    connect r x y = (x * y.place (pt r 0 + ·)).map (fun v => ∑ i, v i) := by
  rw [Sheet.mul_def, Sheet.map_zipWith]
  rfl

/-- Trace-back sheet with no other data. -/
def sumBack : Back Space K (I → K) :=
  .singleton {
    toFun := fun v => ∑ i, v i
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum] }

theorem sumBack_applyTo (x : Sheet Space (I → K)) :
    sumBack.applyTo x = x.map (fun v => ∑ i, v i) := by
  rw [Back.applyTo, sumBack, Sheet.singleton_zipWith]
  rfl

theorem cost_connect (p : Price Space K) (r : ℝ) (x y : Sheet Space (I → K)) :
    p.cost (connect r x y) = bill p sumBack (x * y.place (pt r 0 + ·)) := by
  rw [connect_eq_map, bill, sumBack_applyTo]

section
variable [SheetAPI] {p : Price Space K} {τ}
  (hp : p.MetricLaw τ) (hs : τ.side = 0)
  {x x' y y' : Sheet Space (I → K)}
include hp hs

theorem cost_connect_same (r : ℝ) (hx : Same p x x') (hy : Same p y y') :
    p.cost (connect r x y) = p.cost (connect r x' y') := by
  rw [cost_connect, cost_connect]
  exact (hx.mul (hy.translate hp.toLaw hs (Price.flatGap_dist hp.gap_eq) _)).bill _

theorem cost_connect_blend {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (r : ℝ) {x'' y''} (hx : Sheet.Blend a b x x' x'') (hy : Sheet.Blend a b y y' y'') :
    p.cost (connect r x'' y'') ≤
      (a : EReal) * p.cost (connect r x y) + (b : EReal) * p.cost (connect r x' y') := by
  apply hp.toLaw.sheet.blend hs (Price.flatGap_dist hp.gap_eq) ha hb hab
  apply hx.zipWith
  apply hy.place
  intro u v
  rw [smul_add, smul_add, add_add_add_comm (_ • pt _ _) (a • u), ← add_smul,
    hab, one_smul]

end

namespace Panel

variable {T : Thermal K} {A B : Lab finiteKit}

theorem draw_prod_outer (x : Panel T A) (y : Panel T B) (b t) :
    (x.prod y).draw b t = outer (x.draw b t) (y.draw b t) := by
  rw [outer_eq_map_mul]
  rfl

theorem bill_eq [Fintype A] (x y : Panel T A) (J i w) :
    x.bill y J i w = (T.p i w).cost
      (connect (i.s * J) (x.draw i.b (T.tag i w)) (y.draw i.b (T.tag i w))) := by
  rw [connect_eq_map]
  simp only [bill, finsum_eq_sum_of_fintype]

theorem bill_prod [SheetAPI] (x y : Panel T A) (x' y' : Panel T B) (J i w) :
    (x.prod x').bill (y.prod y') J i w = x.bill y J i w + x'.bill y' J i w := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let : Fintype (A.prod B) := inferInstanceAs (Fintype (A × B))
  rw [bill_eq, bill_eq, bill_eq, draw_prod_outer, draw_prod_outer]
  rw [connect_outer, (T.law i w).toLaw.sheet.mul]

end Panel

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
