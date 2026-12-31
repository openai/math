module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.Spring
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Palette
import Mathlib.MeasureTheory.Function.Floor

/-!
# Radial stripes

Sample finitely many radii on each tick; always from above.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

open ArithmeticGeometry.Langlands

open WChip MT Analysis.Langlands.Square MeasureTheory Filter

variable (r : Run)

/-- Discrete grid on the relative price interval [1,p]. -/
abbrev Grid (i : ℕ) : Type := Set.Icc (i+1) (r.P.p * (i+1))

def radius (i) (k : r.Grid i) : r.Radius :=
  ⟨(k : ℕ) / ((i : ℝ) + 1), by
    constructor
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast k.2.1
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast k.2.2⟩

variable (W : ℕ → PosReal)

/-- Grid selector for each radius. -/
def sample (i : ℕ) : SimpleFunc Xi (r.Grid i) where
  toFun x := Set.projIcc _ _ (Nat.le_mul_of_pos_left _ r.P.prime.out.pos)
    ⌈price r.P.p x.2 / r.base W i * (i + 1 : ℝ)⌉₊
  measurableSet_fiber' k := by
    apply (measurableSet_singleton _).preimage
    apply Measurable.comp (g := Set.projIcc _ _ _) (measurable_of_countable _)
    apply Measurable.nat_ceil
    unfold price
    fun_prop
  finite_range' := Set.toFinite _

theorem sample_bounds (i) (x : Xi)
    (hx : x.2 ∈ shell r.P.p (start r.P.p (r.base W i))) :
    let b := price r.P.p x.2
    (r.radius i (r.sample W i x) : ℝ) * r.base W i ∈
      Set.Icc b ((1 + 1 / (i + 1 : ℝ)) * b) := by
  let e := (r.base W i : ℝ)
  intro b
  let y := b / e * (i + 1 : ℝ)
  have he : 0 < e := (r.base W i).2
  have hb : e < b ∧ b ≤ r.P.p * e := price_mem _ hx
  have hb0 := he.trans hb.1
  have hy : ⌈y⌉₊ ∈ Set.Icc (i+1) (r.P.p * (i+1)) := by
    constructor
    · have : (i + 1 : ℝ) ≤ y := le_mul_of_one_le_left (by positivity) ((one_le_div he).mpr hb.1.le)
      exact_mod_cast this.trans (Nat.le_ceil y)
    · rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mpr hb.2) (by positivity)
  have hs : r.sample W i x = ⟨_, hy⟩ := Set.projIcc_of_mem (hy.1.trans hy.2) hy
  rw [hs]
  change ((⌈y⌉₊ : ℝ) / (i + 1) * e) ∈ _
  constructor
  · rw [← div_le_iff₀ he, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil y
  · rw [← le_div_iff₀ he, div_le_iff₀ (by positivity)]
    refine (Nat.ceil_lt_add_one (show 0 ≤ y by unfold y; positivity)).le.trans ?_
    unfold y
    field_simp
    linarith [hb.1]

def swatch (i) : r.Stripe →+* (r.Grid i → AinfC r.P.p) where
  toFun z k := z i (r.radius i k)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem swatch_num (i : ℕ) (z : ℕ → ℕ) :
    r.swatch i (Stripe.num r z) = z i := by
  funext k; rw [Pi.natCast_apply]; rfl

instance (P : Spread) (n : ℕ) : PPow P.p (Word P.first.K n) :=
  ppow P.first n P.first_ell

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well

open EN Period

variable [Env] {r : Run} {W : ℕ → PosReal} (w : r.Spring W)

abbrev swatch (i : ℕ) : r.Stripe →+*
    Mor ((w.geo i).socket.cell (r.First i)) ((w.geo i).socket.cell (r.First i)) :=
  ((w.chip i).paint (r.sample W i) (r.First i)).comp (r.swatch i)

theorem swatch_apply (i) (z) :
    w.swatch i z = (w.chip i).paint (r.sample W i) (r.First i) (r.swatch i z) := rfl

theorem swatch_num (i : ℕ) (z : ℕ → ℕ) :
    w.swatch i (Run.Stripe.num r z) = z i := by
  rw [swatch_apply, Run.swatch_num, map_natCast]

end OAI.NumberTheory.Langlands.WeightMonodromy.Well
