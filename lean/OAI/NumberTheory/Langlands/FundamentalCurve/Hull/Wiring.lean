module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Transit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Settlement

/-!
# Arming reactors by assembly on a payroll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Reactor ED ED.Code MeasureTheory Filter
open scoped Ac

variable [Division] [TorsionData] [Phases]
variable {Λ d I J : Type} [Fintype d] [Fintype I] [Fintype J]
variable {Ω : Type} [MeasurableSpace Ω]

/-- Configured star, usable in the Hull wiring. -/
structure Payroll
    (M : Λ → Mat)
    (μ : Measure Ω) (label : Ω → Λ) (g T : Ω → Mat3) (v : Ω → ℝ)
    (n : ℕ) (σ : Bool)
    (c : Config I J) (B : Mat) : Prop where
  size : (-B.det).toNat = n^2
  ok : c.OK B
  tilt (l) : c.OK (B + M l)
  real (l t) : RealEntries ((rates c (B + M l)).width t)
  mass : (salaryMeasure μ (signed σ n) T).real Set.univ = (n:ℝ)^2
  settle : Settlement σ μ g v
    (fun w ↦ rates c (B + M (label w)))
    (salaryMeasure μ (signed σ n) T)
    (salary (signed σ n) g T v)

/-- Payroll availability, the numerical part of the construction. -/
class PayrollAPI : Prop where
  avail {Λ : Type} [Finite Λ] (M : Λ → Mat)
    (symm : ∀ l, (M l).IsSymm)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (label : Ω → Λ) {a : ℝ} {g T : Ω → Mat3} (v : Ω → ℝ)
    (cal : Gram.Calibrated a μ g T)
    (charge : ∀ w, T w = entries (M (label w))) :
    ∀ᶠ n in atTop, ∀ σ, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (c : Config I J) (B : Mat), Payroll M μ label g T v n σ c B

variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {Y : D}
variable {L : Keys d} {Q : Λ → Tilt d} {μ : Measure Ω} {label : Ω → Λ}
variable {g T : Ω → Mat3} {v : Ω → ℝ}
variable {n : ℕ} {σ : Bool} {c : Config I J} {B : Mat}

lemma Payroll.landed (p : Payroll (fun l ↦ toll L (Q l)) μ label g T v n σ c B)
    {t : K0 →+* Mor Y Y} {r : Scanner d Y} {b : Charts Y}
    (rich : Rich L Q μ label g v t r b) :
    Landed σ (salaryMeasure μ (signed σ n) T) (salary (signed σ n) g T v)
      (b (yard I J)) (station c B L t r).furnace := by
  apply p.settle.landed
  obtain ⟨_, _, _, _, s, z, sale, hf, booth, disp, geo, rfl⟩ := rich
  rw [← hf.transit]
  have bz (l : Λ) :=
    (booth l).bazaar (station c B L (s l) (z l)) (geo l c B p.ok (p.tilt l))
      (fun j k ↦ ⟨_, edge_lin c B j k⟩)
  apply hf.bazaar _ bz
  intro a K H offers
  let price l := rates c (B + toll L (Q l))
  exact disp _ K H (fun l ↦ (price l).count a) (fun l ↦ (price l).width a)
    (fun l ↦ p.real l a) offers

lemma Payroll.card {M : Λ → Mat} (p : Payroll M μ label g T v n σ c B) :
    (Fintype.card (coreCol B).pos : ℝ) = (n:ℝ)^2 := by
  rw [coreCol, ← Fintype.card_congr (Col.positions _), Fintype.card_fin, p.size, Nat.cast_pow]

open Matrix in
lemma wiring [PayrollAPI] : HullAPI := by
  constructor
  intro Λ d _ _ L full Q sy Ω _ μ _ a β g T v label cal charge
    ι U ci C D _ _ _ _ _ _ X Y k shows s t lands r z pre post matching
  have symm (l) : (toll L (Q l)).IsSymm := by
    rw [toll, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (sy l).eq, Matrix.mul_assoc]
  filter_upwards [PayrollAPI.avail _ symm label v cal charge] with n ok σ
  obtain ⟨I, J, _, _, c, B, p⟩ := ok σ
  have cost : salaryCost μ β σ n g =
      Fintype.card (coreCol B).pos * salaryCost μ β σ 1 g := by
    simp only [p.card, salaryCost, Nat.cast_one, one_pow, one_mul]
  rw [Backed, cost]
  apply shows.armed (z := yard I J) ci (p.mass.trans p.card.symm)
    (fun i ↦ (station c B L (s i) (r i)).furnace)
    (fun i ↦ (pre i).airworthy c B L p.ok)
  rw [matching.transit c B L r lands shows.spans full p.ok p.tilt]
  exact p.landed post

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
