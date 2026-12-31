module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Payout
public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Silver

/-!
# Funding the account from ledger cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open MeasureTheory.Langlands

open _root_.MeasureTheory Down Spindle ED
open scoped Ac

variable {G C : Ac} [Abel G] [Measured G] [Abel C] [Measured C]
  {X : G} {Y : C} {R : Type} [MeasurableSpace R] {f : AF G C}

/-- The ledger meter on each column. -/
abbrev Panels (Y : C) (R : Type) [MeasurableSpace R] :=
  (c : Col) → Meter (Sb (c.eval Y)) R

/-- Reserve law on regular column cuts. -/
def Reserve (l : Panels Y R) (c : Col) (U : Sb (c.eval Y)) (ν : Measure R) : Prop :=
  ∀ P, MeasurableSet P → ν P = ENNReal.ofReal (rk (U ⊓ (l c).cell P))

/-- Account pays the reserve on each cut. -/
def Funded (x : Lens f X Y) (l : Panels Y R) (a : Account G R) : Prop :=
  ∀ c U, Reserve l c ((x.col c).cut U) (a.law U.obj)

lemma funded_of (x : Lens f X Y) (l : Panels Y R)
    (t : TightAF f) (s : Silver x l)
    (r : ∀ c U, ∃ ν, Reserve l c ((x.col c).cut U) ν) :
    ∃ a, Funded x l a := by
  classical
  let lines (P) := if p : MeasurableSet P then (s.length p t).choose else len G
  have h (P) (p : MeasurableSet P) (c U) :
      (lines P).sb U = rk ((x.col c).cut U ⊓ (l c).cell P) := by
    simp only [lines, dite_eq_left p]
    exact (s.length p t).choose_spec c U
  obtain ⟨a,e⟩ := Account.make s.stock lines (fun c U ↦ by
    obtain ⟨ν,b⟩ := r c U
    exact ⟨by rw [h _ .univ,Meter.cell_univ,inf_top_eq,t.cut_rk],
      ν, fun P p ↦ by rw [b P p,h P p]⟩)
  refine ⟨a,fun c U P p ↦ ?_⟩
  rw [a.apply _ p, e, ← h P p]
  rfl

variable {x : Lens f X Y} {l : Panels Y R} {a : Account G R}

lemma Funded.unique (h : Funded x l a) {c U ν}
    (k : Reserve l c ((x.col c).cut U) ν) : ν = a.law U.obj :=
  Measure.ext fun P p ↦ (k P p).trans (h c U P p).symm

variable {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {F : Cloth S A} [F.Still] {Ω : Type} [MeasurableSpace Ω]
  {m : Meter F.Pool Ω} {π : Ω → R}

/-- Base ledger common cells. -/
structure Recorded (x : Lens f (A 0) Y) (l : Panels Y R)
    (m : Meter F.Pool Ω) (π : Ω → R) : Prop where
  meas : Measurable π
  cell {P} : MeasurableSet P → x.cut (m.cell (π ⁻¹' P) 0) = (l .one).cell P

variable {x : Lens f (A 0) Y} (t : TightAF f) (r : Recorded x l m π)

include t

private lemma mark {E} (e : MeasurableSet E) :
    m.measure E = ENNReal.ofReal (rk (x.cut (m.cell E 0))) := by
  rw [t.cut_rk,m.measure_apply e,Cloth.Pool.rk_at (m.cell E) 0,
    ← Cloth.Pool.rk_at ⊥ 0,Cloth.Pool.bot_apply,Sb.rk_bot,sub_zero]

include r

lemma Recorded.map : Measure.map π m.measure = (l .one).measure := by
  ext P p
  rw [Measure.map_apply r.meas p,mark (x := x) t (r.meas p),r.cell p,(l .one).measure_apply p,
    Sb.rk_bot,sub_zero]

lemma Recorded.registers (h : Funded x l a) :
    a.Registers m.measure π (fun E ↦ m.cell E 0) := by
  intro E e
  rw [mapOrZero_eq_map r.meas.aemeasurable]
  ext P p
  rw [Measure.map_apply r.meas p,Measure.restrict_apply (r.meas p),Set.inter_comm,
    mark (x := x) t (e.inter (r.meas p)),Meter.cell_inter _ e (r.meas p),
    Cloth.Pool.inf_apply,Lens.cut_inf _ t.exact,r.cell p]
  exact h .one (m.cell E 0) P p

omit t r in
lemma Funded.base (h : Funded x l a) : a.law (A 0) = (l .one).measure := by
  ext P p
  have b := h .one ⊤ P p
  rw [a.apply _ p,Lens.cut_top,top_inf_eq] at b
  rw [a.apply _ p,(l .one).measure_apply p,Sb.rk_bot,sub_zero,← b,
    ← (a.line P).sb_top (A 0)]
  rfl

omit t r in
lemma Funded.covers (h : Funded x l a) (s : Generated (A 0)) {g : R → ℝ}
    (i : Integrable g (l .one).measure) : a.Covers g :=
  a.covers s (by rw [h.base]; exact i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
