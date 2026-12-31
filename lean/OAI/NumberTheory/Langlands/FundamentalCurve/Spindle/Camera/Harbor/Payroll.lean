module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Receipts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmStudio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.LowBudget

/-!
# High relaxation is salaried
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

variable [LengthComplete D]

open _root_.MeasureTheory Reactor
variable {c : Col} (x : a.scorecard w c)

omit [LengthComplete D] in
lemma note_reg (r : Phase M w) (i) :
    (a.play (canvas U r) c i).reg (a.array x i) ↔
    (a.high (canvas U r) c i).reg (x i) :=
  (a.dial w c i).write_reg (d := a.drum w c i) (a.frame (canvas U r) i) (a.lined ..) _

omit [LengthComplete D] in
lemma note (r : Phase M w) (i A) :
    (a.play (canvas U r) c i).deg (a.array x i) A =
      (a.low (canvas U r) c i).deg (x i) A :=
  (a.dial w c i).write_fee _ _ _ _ _

lemma split_income (r : Phase M w) (i A) :
    (a.high (canvas U r) c i).deg (x i) A =
      (a.play (canvas U r) c i).deg (a.array x i) A +
      portion (x i) (fun z => z.print A) := by
  rw [note,a.high_fee]; rfl

variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

lemma matinee {K} (hh : p.reg w c K) :
    ∃ x, p.gallery w c x = K ∧ p.Flash (a.array x) := by
  obtain ⟨z,rfl,h⟩ := p.flash hh
  let y : a.scorecard w c := fun i => (a.dial w c i).read (z i)
  have e : a.array y = z := funext fun i => (a.dial w c i).forth (h.sound i).1
  exact ⟨y,congrArg p.q e,e.symm ▸ h⟩

variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]

variable (w)

abbrev crew (M) (U : UFrame I) (w) : Beam M U w w.channel := canvas U 1

abbrev Day (w) (c) := p.film (w := w) (still U 1) c

variable (c)

lemma crew_release :
    ∃ d, LimAll (p.gallery w c) (a.high (crew M U w) c) d := by
  apply LimAPI.bdd _ (fun _ => zero_lt_one) (a.high_ax _ c)
  · intro X _ Y _
    simp only [one_mul]
    exact a.floor_cost (w := w) 1 id c X Y
  · intro X h
    simp only [one_mul]
    exact a.high_bounded (w := w) 1 id c h

def payroll := (p.crew_release w c).choose

lemma crew_all : LimAll (p.gallery w c) (a.high (crew M U w) c) (p.payroll w c) :=
  (p.crew_release w c).choose_spec

variable {w c}
abbrev collect (x : a.scorecard w c) (A) := ∫ z : LeafBox Λ w, z.print A ∂(audience x).toMeasure

lemma to_high (h : p.Flash (a.array x)) (A) :
    Tendsto (fun i => (a.high (crew M U w) c i).deg (x i) A)
      U.f (𝓝 ((p.Day w c).deg (p.gallery w c x) A + collect x A)) :=
  ((Match.tends (h.lift (still U 1)) A).add
    (viewership x (a.pearl_print w A).glass).2).congr fun i => (split_income x 1 i A).symm

abbrev crew_lift (x : a.scorecard w c) :=
  Got (p.gallery w c) (a.high (crew M U w) c) (p.payroll w c) x

lemma to_low (h : p.crew_lift x) (A) :
    Tendsto (fun i => (a.play (crew M U w) c i).deg (a.array x i) A)
      U.f (𝓝 ((p.payroll w c).deg (p.gallery w c x) A - collect x A)) :=
  ((Match.tends h A).sub (viewership x (a.pearl_print w A).glass).2).congr fun i =>
    sub_eq_iff_eq_add.mpr (split_income x 1 i A)

omit [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ] in
lemma day_reg (h : p.Flash (a.array x)) :
    ∀ᶠ i in U.f, (a.high (crew M U w) c i).reg (x i) :=
  Eventually.of_forall fun i => (note_reg x 1 i).mp (h.sound i)

lemma crew_reg (h : p.crew_lift x) :
    ∀ᶠ i in U.f, (a.play (crew M U w) c i).reg (a.array x i) :=
  h.regular.mono fun i hi => (note_reg x 1 i).mpr hi

lemma payroll_reg : (p.payroll w c).reg = p.reg w c := by
  classical
  ext K
  constructor
  · intro hk
    obtain ⟨x,rfl,h⟩ := (p.crew_all w c).attain _ hk
    exact Match.reg_lim (x := a.array x) (p.all (still U 1) c)
      one_interior (p.crew_reg _ h) (p.to_low _ h 1)
  · intro hk
    obtain ⟨x,rfl,h⟩ := p.matinee hk
    exact Match.reg_lim (x := x) (p.crew_all w c) one_interior
      (p.day_reg _ h) (p.to_high _ h 1)

lemma flash_high (h : p.Flash (a.array x)) : p.crew_lift x := by
  classical
  have r : (p.Day w c).reg (p.gallery w c x) := h.reg
  have k : (p.payroll w c).reg (p.gallery w c x) := by rw [p.payroll_reg]; exact r
  apply Match.via (x := x) (p.crew_all w c) one_interior (p.day_reg _ h)
  have m := p.to_high x h 1
  convert! m using 2
  apply le_antisymm _
    ((Match.cap (x := x) (p.crew_all w c) (interior_subset one_interior)
      (p.day_reg _ h) k).bound m)
  obtain ⟨y,e,t⟩ := (p.crew_all w c).attain _ k
  have v : (p.payroll w c).deg (p.gallery w c y) 1 - collect y 1 ≤
      (p.Day w c).deg (p.gallery w c y) 1 :=
    (Match.cap (x := a.array y) (p.all (still U 1) c) (interior_subset one_interior)
      (p.crew_reg _ t) (show (p.Day w c).reg (p.gallery w c y) from e.symm ▸ r)).bound
        (p.to_low y t 1)
  rw [e,collect,p.share_eq e] at v
  exact sub_le_iff_le_add.mp v

lemma salary (h : p.Flash (a.array x)) (A) :
    (p.payroll w c).deg (p.gallery w c x) A =
      (p.Day w c).deg (p.gallery w c x) A + collect x A :=
  tendsto_nhds_unique (Match.tends (p.flash_high _ h) _) (p.to_high _ h _)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
