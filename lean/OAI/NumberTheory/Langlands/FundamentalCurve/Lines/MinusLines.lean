module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations

/-! # Building lines from negative-depth data -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open ArithmeticIntersections Arith
open scoped Ac NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    {R : Arith}

structure Minus (f : Profile G → R.UnitForm) : Prop where
  zero : f 0 = 0
  add (p q) : f (p + q) = f p + f q
  nonpos (p) : f p ≤ 0
  degree (p) : (f p).deg = -p.mass
  apart {p q} : p ⊓ q = 0 → IsLUB {f p, f q} 0
  invert (p) : ∃ a, f p + a = 0

namespace Minus

variable {f : Profile G → R.UnitForm} (h : Minus f)

include h in
theorem lub (p q) : IsLUB {f p, f q} (f (p ⊓ q)) := by
  have he : (p - q) ⊓ (q - p) = 0 := by
    ext x
    simp [Profile.sub_apply]
    grind
  have g : IsLUB {f (p-q) + f (p ⊓ q), f (q-p) + f (p ⊓ q)} (0 + f (p ⊓ q)) :=
    Form.lub_reframe (Form.lub_tensor (h.apart he) _) _
  rwa [← h.add, ← h.add, p.sub_add_inf, zero_add, inf_comm, q.sub_add_inf,
    inf_comm] at g


def tw : Profile G →+ R.Twist where
  toFun p := ⟨f p, (h.invert p).choose, (h.invert p).choose_spec⟩
  map_zero' := Twist.ext h.zero
  map_add' p q := Twist.ext (h.add p q)

def step (p : Profile G) (t : ℝ) :=
  h.tw ((-t).toNNReal • p) - h.tw (t.toNNReal • p)

theorem step_sub (p) (a b : ℝ≥0) :
    h.step p (a - b) = h.tw (b • p) - h.tw (a • p) := by
  rw [step, sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, ← add_smul, ← add_smul]
  congr 2
  ext
  simp
  grind

private theorem split (x : ℝ) : ∃ a b : ℝ≥0, x = a - b :=
  ⟨x.toNNReal, (-x).toNNReal, by simp⟩

theorem step_add (p) (x y : ℝ) :
    h.step p (x+y) = h.step p x + h.step p y := by
  obtain ⟨a,b,rfl⟩ := split x
  obtain ⟨c,d,rfl⟩ := split y
  rw [sub_add_sub_comm, ← NNReal.coe_add, ← NNReal.coe_add, step_sub, step_sub,
    step_sub, add_smul, add_smul, map_add, map_add, sub_add_sub_comm]

theorem step_mono (p) : Monotone (h.step p) := by
  intro x y hxy
  rw [← sub_add_cancel y x, step_add]
  apply le_add_of_nonneg_left
  rw [step, Real.toNNReal_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hxy)),
    zero_smul, map_zero, sub_nonneg]
  exact h.nonpos _

theorem step_negative (p) : (h.step p (-1)).form = f p := by
  have e : h.step p (-1) = h.tw p := by simpa using h.step_sub p 0 1
  rw [e]; rfl

private theorem degAdd (x y : R.UnitForm) : (x+y).deg = x.deg + y.deg := by
  rw [add_comm x.deg]
  simpa only [R.rank_unit, mul_one] using! Form.deg_vadd_unit x y


theorem step_degree (p) (t) : (h.step p t).form.deg = p.mass * t := by
  obtain ⟨a, b, rfl⟩ := split t
  have e := congrArg (fun u : R.Twist => u.form.deg)
    (sub_add_cancel (h.tw (b • p)) (h.tw (a • p)))
  rw [Twist.form_add, degAdd, ← step_sub] at e
  have g (q) : (h.tw q).form.deg = -q.mass := h.degree q
  rw [g, g, Profile.mass_smul, Profile.mass_smul] at e
  linarith

theorem step_scale (c : ℝ≥0) (p : Profile G) (t : ℝ) :
    h.step (c • p) t = h.step p (c * t) := by
  obtain ⟨a, b, rfl⟩ := split t
  rw [mul_comm, sub_mul, ← NNReal.coe_mul, ← NNReal.coe_mul,
    step_sub, step_sub, mul_smul, mul_smul]

def lines : Lines G R where
  path p t := (h.step p t).form
  mono p _ _ k := h.step_mono p k
  path_zero p := by simp [step]
  path_add p s t := by rw [step_add, Twist.form_add]
  deg := h.step_degree
  scale _ _ _ := by rw [step_scale]
  add p q t := by
    rw [← Twist.form_add]
    simp only [step, smul_add, map_add, sub_add_sub_comm]
  lub p q := by simpa only [step_negative] using h.lub p q

theorem lines_negative (p) : h.lines.negative p = f p := h.step_negative p

end Minus

theorem minus (L : Lines G R) : Minus L.negative where
  zero := L.negative_zero
  add := L.negative_add
  nonpos := L.negative_le
  degree := L.deg_negative
  apart {p q} hpq := by simpa only [hpq, negative_zero] using L.negative_inf p q
  invert p := ⟨_, L.path_opposite p (-1)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
