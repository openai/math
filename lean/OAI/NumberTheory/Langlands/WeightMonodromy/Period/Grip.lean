module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pivot
public import OAI.NumberTheory.Langlands.BoxBook
import Mathlib.Algebra.Group.Pi.Units

/-!
# A single column with unit pivot

If a scalar page reading has a unit pivot coordinate (it 'grips' that axis),
then there is a pivotal form, equivalent both as to fibers of the output
and as to horizontal positive reading on the column. This lets us regard
a gripping reading as a special case of a chart reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open PageMatrix OpMat

variable {I T : Type} {P : Spread} {U : UFrame T}
  {K : Kit P U} {M : T → Type} {s : I → Bool}

/-- Unit pivot: change in reading is a unit coefficient times change
in a distinguished coordinate, with the other coordinates held fixed. -/
def Grips (i : I) (f : K.Pen s M (s i)) : Prop :=
  ∃ u : ∀ t, M t → (P.sheet (s i)).O, (∀ t a, IsUnit (u t a)) ∧
    ∀ t a (x y : K.Grid s t), (∀ j, j ≠ i → x j = y j) →
      f t a x - f t a y = Word.mk _ (u t a) * (x i - y i)

variable {i : I} {f : K.Pen s M (s i)}

namespace Grips

theorem one (h : ∀ t a (x y : K.Grid s t), (∀ j, j ≠ i → x j = y j) →
    f t a x - f t a y = x i - y i) :
    Grips i f := by
  refine ⟨1, fun _ _ => isUnit_one, ?_⟩
  simpa using h

theorem add {g : K.Pen s M (s i)} (h : Grips i f)
    (hg : ∀ t a (x y : K.Grid s t), (∀ j, j ≠ i → x j = y j) → g t a x = g t a y) :
    Grips i (f + g) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, fun t a x y hxy => ?_⟩
  rw [Post.add_apply, Post.add_apply, hg t a x y hxy, add_sub_add_right_eq_sub, h t a x y hxy]

theorem sub {g : K.Pen s M (s i)} (h : Grips i f)
    (hg : ∀ t a (x y : K.Grid s t), (∀ j, j ≠ i → x j = y j) → g t a x = g t a y) :
    Grips i (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add fun t a x y hxy => congrArg Neg.neg (hg t a x y hxy)

/-- Normalize the pivot. -/
theorem normalize (h : Grips i f) :
    ∃ (z : PivotPen K s M (cell i)) (v : ∀ t, M t → (P.sheet (s i)).O),
      IsUnit v ∧ z.f () = f.mul (K.coef _ v) := by
  obtain ⟨u, hu, h⟩ := h
  have hu' : IsUnit u := Pi.isUnit_iff.mpr fun t => Pi.isUnit_iff.mpr (hu t)
  let v := (hu'.unit⁻¹).val
  have vu : v * u = 1 := Units.inv_mul _
  refine ⟨⟨fun _ => f.mul (K.coef _ v), ?_⟩, v, Units.isUnit _, rfl⟩
  intro t a x y hxy j
  have h' (k : I) (hk : k ≠ i) : x k = y k :=
    (Pivot.rest_eq _).mp hxy k (by simpa [Set.mem_range, eq_comm] using hk)
  have hva : v t a * u t a = 1 := congrFun (congrFun vu t) a
  change (f.mul (K.coef _ v)) t a x - (f.mul (K.coef _ v)) t a y = x i - y i
  rw [Post.mul_apply, Post.mul_apply, Kit.coef_apply, Kit.coef_apply, ← mul_sub,
    h t a x y h', ← mul_assoc, ← map_mul, hva, map_one, one_mul]

end Grips

/-- A singleton pivot reading represents a scalar reading, if it differs by
a unit multiple. -/
def Form (f : K.Pen s M (s i)) (z : PivotPen K s M (cell i)) : Prop :=
  ∃ v, IsUnit v ∧ z.f () = f.mul (K.coef _ v)

theorem Grips.form (h : Grips i f) : ∃ z, Form f z := normalize h

namespace Form

variable {z : PivotPen K s M (cell i)}

theorem fibers (h : Form f z) (t a x y) :
    z.read t a x = z.read t a y ↔ f t a x = f t a y := by
  have h₀ : z.read t a x = z.read t a y ↔ z.f () t a x = z.f () t a y :=
    ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
  obtain ⟨v, hv, h⟩ := h
  rw [h₀, h, Post.mul_apply, Post.mul_apply, Kit.coef_apply, Kit.coef_apply]
  have hv' := Pi.isUnit_iff.mp (Pi.isUnit_iff.mp hv t) a
  exact (hv'.map _).mul_right_inj

variable [DecidableEq I] {R : Type} [Ring R] (p : Postal K M R)

theorem cols (h : Form f z) :
    ∃ w : Matrix Unit Unit R, IsUnit w ∧ z.cols p = p.col s f * w := by
  have eq : z.cols p = p.col (b := s i) s (z.f ()) := by ext; rfl
  obtain ⟨v, hv, h⟩ := h
  rw [eq, h, p.col_mul]
  exact ⟨_, (hv.map (p.coeff _)).map knob, rfl⟩

variable [Fintype I]

theorem split (h : Form f z) : CSplit (p.col s f) := by
  have hz : CSplit (z.cols p) := ⟨_, z.prj_cols p⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h.cols p
  have hs := hz.mul (CSplit.of_isUnit (Units.isUnit w⁻¹))
  rwa [hw, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hs

theorem cpos {S : Type*} [MetricSpace S] [Zero S]
    (Q : SplitBook (Matrix I I R) S) (h : Form f z) :
    Q.cpos (z.cols p) = Q.cpos (p.col s f) := by
  have hz : CSplit (z.cols p) := ⟨_, z.prj_cols p⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h.cols p
  exact Q.cpos_eq_of_mul hz.reg (h.split p).reg
    ⟨(w⁻¹).val, by rw [hw, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]⟩ ⟨_, hw.symm⟩

end Form

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
