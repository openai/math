module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Twist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
import OAI.NumberTheory.Langlands.Sq.SqLength
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# An account, or measure-valued length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open _root_.MeasureTheory Down Spindle
open scoped Ac

/-- Each event is assigned a length; evaluation on each object is a measure. -/
structure Account (G : Ac) [Abel G] [Measured G] (Ω : Type) [MeasurableSpace Ω] where
  line : Set Ω → Length G ℝ
  law : G → Measure Ω
  apply (X : G) {P} : MeasurableSet P → law X P = ENNReal.ofReal (line P X)
  amount (X : G) : line Set.univ X = len G X

variable {G : Ac} [Abel G] [Measured G] {Ω : Type} [MeasurableSpace Ω] {X Y : G}

/-- Stock condition. -/
def Generated (X : G) : Prop := ∀ Y : G, ∃ c : Col, Nonempty (Sq (c.eval X) Y)

namespace Account

open MeasureTheory.Langlands

/-- Build an account from the event lengths with measures given on column cuts. -/
lemma make (g : Generated X) (l : Set Ω → Length G ℝ)
    (h : ∀ (c : Col) (U : Sb (c.eval X)),
      (l Set.univ).sb U = rk U ∧
      ∃ μ : Measure Ω, ∀ P, MeasurableSet P → μ P = ENNReal.ofReal ((l P).sb U)) :
    ∃ a : Account G Ω, a.line = l := by
  have amt (Y) : l Set.univ Y = len G Y := by
    obtain ⟨c,⟨q⟩⟩ := g Y
    have i := (h c q.hi).1
    rw [q.sb_hi, (h c q.lo).1, q.rk_hi] at i
    exact add_right_cancel i
  have goods (Y) : ∃ μ : Measure Ω, ∀ P, MeasurableSet P → μ P = ENNReal.ofReal (l P Y) := by
    obtain ⟨c,⟨q⟩⟩ := g Y
    obtain ⟨u,hu⟩ := (h c q.lo).2
    obtain ⟨v,hv⟩ := (h c q.hi).2
    have : IsFiniteMeasure u := ⟨by rw [hu _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    have le : u ≤ v := Measure.le_iff.mpr fun P p ↦ by
      rw [hu P p, hv P p]
      exact ENNReal.ofReal_le_ofReal ((l P).sb_mono q.lo_le_hi)
    refine ⟨v - u, fun P p ↦ ?_⟩
    rw [Measure.sub_apply p le, hu P p, hv P p, q.sb_hi,
      ← ENNReal.ofReal_sub _ ((l P).sb_nonneg _), add_sub_cancel_right]
  choose law eq using goods
  exact ⟨⟨l,law,fun Y {_} => eq Y _,amt⟩,rfl⟩

variable (a : Account G Ω)

instance (X : G) : IsFiniteMeasure (a.law X) :=
  ⟨by rw [a.apply X MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

@[simp] lemma total (X : G) : (a.law X).real Set.univ = len G X := by
  rw [measureReal_def, a.apply X MeasurableSet.univ, a.amount, ENNReal.toReal_ofReal ((len G).nonneg X)]

@[simp] lemma absent : a.law 0 = 0 := by
  ext P p; rw [a.apply _ p]; simp


lemma add {Z : G} {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) :
    a.law Y = a.law X + a.law Z := by
  ext P s
  rw [a.apply _ s, Measure.add_apply, a.apply _ s, a.apply _ s, (a.line P).add h,
    ENNReal.ofReal_add ((a.line P).nonneg _) ((a.line P).nonneg _)]

def Covers (f : Ω → ℝ) := ∀ Y, Integrable f (a.law Y)

lemma covers (g : Generated X) {f : Ω → ℝ} (i : Integrable f (a.law X)) :
    a.Covers f := by
  have col (c : Col) : Integrable f (a.law (c.eval X)) := by
    induction c with
    | zero => rw [Col.eval,a.absent]; exact integrable_zero_measure
    | one => exact i
    | plus c d l r => rw [Col.eval,a.add (bip.short_inl ..)]; exact l.add_measure r
  intro Y
  obtain ⟨c,⟨q⟩⟩ := g Y
  refine (col c).mono_measure (Measure.le_iff.mpr fun P p ↦ ?_)
  rw [a.apply _ p, a.apply _ p]
  exact ENNReal.ofReal_le_ofReal (((a.line P).epic_le q.proj_epic).trans
    ((a.line P).monic_le q.hi.incl_monic))

def amountOf {f : Ω → ℝ} (i : a.Covers f) (n : 0 ≤ f) : Length G ℝ where
  toFun X := ∫ w, f w ∂(a.law X)
  zero := by simp
  nonneg _ := integral_nonneg n
  add h := by rw [a.add h, integral_add_measure (i _) (i _)]


/-- Taxation by a function in an account. -/
def toll {f : Ω → ℝ} (i : a.Covers f) : Toll G where
  p := a.amountOf (f := f ⊔ 0) (fun Y ↦ (i Y).sup (integrable_const _)) le_sup_right
  n := a.amountOf (f := -f ⊔ 0) (fun Y ↦ (i Y).neg.sup (integrable_const _)) le_sup_right

lemma toll_tax {f : Ω → ℝ} (i : a.Covers f) (U : Sb X) :
    (a.toll i).tax U = ∫ w, f w ∂(a.law U.obj) := by
  have e : f ⊔ 0 - (-f ⊔ 0) = f := by
    funext w
    change max (f w) 0 - max (-f w) 0 = _
    rw [sub_eq_iff_eq_add, ← max_add_add_left, add_neg_cancel, add_zero, max_comm]
  have j : Integrable (f ⊔ 0) (a.law U.obj) := (i _).sup (integrable_const _)
  have k : Integrable (-f ⊔ 0) (a.law U.obj) := (i _).neg.sup (integrable_const _)
  exact (integral_sub' j k).symm.trans (congrArg _ e)

lemma toll_less {f : Ω → ℝ} (i : a.Covers f) (t : ℝ)
    (j : a.Covers (fun w ↦ f w - t)) (U : Sb X) :
    net (a.toll i).tax t U = (a.toll j).tax U := by
  unfold net
  rw [toll_tax,toll_tax,integral_sub (i _) (integrable_const _),integral_const,
    total,smul_eq_mul,mul_comm t]; rfl


variable {D : Type} [MeasurableSpace D]

/-- Compatibility of account measure on width cells. -/
def Registers (μ : Measure D) (π : D → Ω) (cell : Set D → Sb X) : Prop :=
  ∀ E, MeasurableSet E → a.law (cell E).obj = mapOrZero π (μ.restrict E)

variable {μ : Measure D} {π : D → Ω} {cell : Set D → Sb X}
  {a} (r : a.Registers μ π cell) (m : Measurable π)
  {f : Ω → ℝ} (i : a.Covers f)

include r m i

omit i in
lemma Registers.measure_eq_map (E : Set D) (hE : MeasurableSet E) :
    a.law (cell E).obj = (μ.restrict E).map π := by
  rw [r E hE, mapOrZero_eq_map m.aemeasurable]

lemma Registers.integrable : Integrable (f ∘ π) μ := by
  have h := i (cell Set.univ).obj
  rw [r.measure_eq_map m Set.univ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h.comp_measurable m

lemma Registers.due {E F} (h : Span E F) :
    (∫ w, f w ∂(a.law (cell F).obj)) - (∫ w, f w ∂(a.law (cell E).obj)) =
    ∫ x in F \ E, f (π x) ∂μ := by
  have big := i (cell F).obj
  have small := i (cell E).obj
  rw [r.measure_eq_map m F h.hi] at big ⊢
  rw [r.measure_eq_map m E h.lo] at small ⊢
  rw [integral_map m.aemeasurable big.aestronglyMeasurable,
    integral_map m.aemeasurable small.aestronglyMeasurable]
  exact (setIntegral_sdiff h.lo (r.integrable m i).integrableOn h.le).symm


lemma Registers.rated (mf : Measurable f) (c : Counts μ cell) :
    Rated μ cell (a.toll i).tax (f ∘ π) where
  toCounts := c
  bdd := ⟨(a.toll i).p X, fun U ↦
    sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg ((a.toll i).p.sb_le U)
      ((a.toll i).n.sb_nonneg U))⟩
  super U V := by
    unfold Toll.tax
    rw [sub_add_sub_comm, sub_add_sub_comm ((a.toll i).p.sb (U ⊔ V)),
      Length.modular, Length.modular]
  meas := mf.comp m
  int := r.integrable m i
  due h := by rw [toll_tax,toll_tax]; exact r.due m i h
  dom {E F} h t := by
    have j : a.Covers (fun w ↦ f w - t) := fun Y ↦ (i Y).sub (integrable_const _)
    let p := (a.toll j).p
    let n := (a.toll j).n
    refine win_le (c.order h) fun U l v ↦ le_trans (b := p.sb (cell F) - p.sb (cell E)) ?_ ?_
    · unfold gain
      rw [toll_less _ _ _ j,toll_less _ _ _ j]
      calc
        (p.sb U - n.sb U) - (p.sb (cell E) - n.sb (cell E))
            = (p.sb U - p.sb (cell E)) - (n.sb U - n.sb (cell E)) := by ring
        _ ≤ _ := (sub_le_self _ (sub_nonneg.mpr (n.sb_mono l))).trans (by gcongr; exact p.sb_mono v)

    · have k : a.Covers (fun w ↦ max (f w - t) 0) := fun Y ↦ (j Y).sup (integrable_const _)
      exact (r.due m k h).le

end Account

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
