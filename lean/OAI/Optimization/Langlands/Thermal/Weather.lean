module

public import OAI.Optimization.Langlands.Thermal.Dynamics
public import OAI.Optimization.Langlands.Thermal.Heat
public import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Climate sequence

Take a sequence of arena states at cubic mesh. Limit gap and mass
functions on all cut sequences.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

abbrev sky := UFrame.omega.f

def δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem δpos (n) : 0 < δ n := by unfold δ; positivity

theorem δle (n) : δ n ≤ 1 := by
  unfold δ
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem limδ : Tendsto δ sky (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

structure Weather (C : Climate) where
  seq : ℕ → Court.{u} C
  bal (n) : (seq n).F.Balanced (δ n ^ 3)

namespace Legs.Balanced

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F : Legs C L}
    {w : ℝ} (h : F.Balanced w)
include h

theorem gap_nonneg (x) : 0 ≤ F.gap x := by
  have e := h.front x
  rw [price_bot, price] at e
  simp at e
  unfold gap
  linarith

theorem out_le : F.out ⊤ ≤ 1 := by
  rw [← h.unit]
  exact sub_nonneg.mp (h.gap_nonneg ⊤)

theorem gap_top : F.gap ⊤ ≤ (C.r⁻¹ + C.θ⁻¹) * w := by
  have e := h.back ⊥
  rw [price_top, price_bot, h.unit, mul_one, neg_neg] at e
  have l : Real.exp (-w / C.r - w / C.θ) ≤ F.out ⊤ := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact e
  rw [gap, h.unit]
  linear_combination (Real.add_one_le_exp _).trans l

theorem bound (l x) : F.μ l x ∈ Set.Icc 0 (C.N : ℝ) := by
  refine ⟨F.μ_nonneg .., ((F.μ_strict l).monotone le_top).trans ?_⟩
  cases l with
  | none =>
    rw [h.unit]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne C.N)
  | some i =>
    calc
      _ ≤ C.N * F.out ⊤ := av_one (fun _ => F.μ_nonneg ..) i
      _ ≤ _ := mul_le_of_le_one_right C.Npos.le h.out_le

end Legs.Balanced

theorem sky_compact {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] {s : Set X} {f : ℕ → X}
    (c : IsCompact s) (h : ∀ᶠ n in sky, f n ∈ s) :
    Tendsto f sky (𝓝 (limUnder sky f)) := by
  obtain ⟨x, -, hx⟩ := c.ultrafilter_le_nhds (f := UFrame.omega.ultra.map f) (le_principal_iff.mpr h)
  change Tendsto f sky (𝓝 x) at hx
  rwa [hx.limUnder_eq]

theorem sky_limit {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] [CompactSpace X]
    (f : ℕ → X) :
    Tendsto f sky (𝓝 (limUnder sky f)) := sky_compact isCompact_univ (.of_forall fun _ => trivial)

namespace Weather

variable (A : Weather C)

abbrev L (n) := (A.seq n).L
abbrev F (n) := (A.seq n).F
abbrev Seq := ∀ n, A.L n

theorem lim_gap_top_sq :
    Tendsto (fun n => (A.F n).gap ⊤ / δ n ^ 2) sky (𝓝 0) := by
  have h := limδ.const_mul (C.r⁻¹ + C.θ⁻¹)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ (fun n => ?_)
  · exact fun n => div_nonneg ((A.bal n).gap_nonneg _) (sq_nonneg _)
  · rw [div_le_iff₀ (pow_pos (δpos n) 2)]
    exact (A.bal n).gap_top.trans_eq (by ring)

theorem lim_gap_top_div :
    Tendsto (fun n => (A.F n).gap ⊤ / δ n) sky (𝓝 0) := by
  simpa [sq, ← div_div, div_mul_cancel₀ _ (δpos _).ne'] using A.lim_gap_top_sq.mul limδ

def massLim (l : C.Leg) (x : A.Seq) : ℝ :=
  limUnder sky fun n => (A.F n).μ l (x n)

def deficit (x : A.Seq) : ℝ := A.massLim none x - 𝔼 i, A.massLim (some i) x

theorem lim_mass (l x) :
    Tendsto (fun n => (A.F n).μ l (x n)) sky (𝓝 (A.massLim l x)) :=
  sky_compact isCompact_Icc (.of_forall fun n => (A.bal n).bound ..)

theorem lim_gap (x) :
    Tendsto (fun n => (A.F n).gap (x n)) sky (𝓝 (A.deficit x)) :=
  (A.lim_mass ..).sub (tendsto_av fun _ => A.lim_mass ..)

theorem deficit_nonneg (x) : 0 ≤ A.deficit x :=
  ge_of_tendsto' (A.lim_gap x) fun n => (A.bal n).gap_nonneg _

theorem deficit_sub (x y) :
    A.deficit (x ⊔ y) + A.deficit (x ⊓ y) ≤ A.deficit x + A.deficit y :=
  le_of_tendsto_of_tendsto' ((A.lim_gap _).add (A.lim_gap _)) ((A.lim_gap _).add (A.lim_gap _))
    fun n => (A.F n).gap_sub ..

theorem massLim_sub (x y) :
    A.massLim none (x ⊔ y) + A.massLim none (x ⊓ y) ≤ A.massLim none x + A.massLim none y :=
  le_of_tendsto_of_tendsto' ((A.lim_mass ..).add (A.lim_mass ..))
    ((A.lim_mass ..).add (A.lim_mass ..)) fun n => (A.F n).μ_sub ..

theorem massLim_super (i x y) :
    A.massLim (some i) x + A.massLim (some i) y ≤
      A.massLim (some i) (x ⊔ y) + A.massLim (some i) (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((A.lim_mass ..).add (A.lim_mass ..))
    ((A.lim_mass ..).add (A.lim_mass ..)) fun n => (A.F n).μ_super ..

theorem massLim_mono (l) : Monotone (A.massLim l) :=
  fun _ _ h => le_of_tendsto_of_tendsto' (A.lim_mass ..) (A.lim_mass ..)
    (fun n => ((A.F n).μ_strict _).monotone (h n))

@[simp] theorem massLim_bot (l) : A.massLim l ⊥ = 0 :=
  (tendsto_const_nhds.congr (fun n => ((A.F n).μ_bot l).symm)).limUnder_eq

@[simp] theorem unit : A.massLim none ⊤ = 1 :=
  (tendsto_const_nhds.congr (fun n => (A.bal n).unit.symm)).limUnder_eq

theorem deficit_bot : A.deficit ⊥ = 0 := by simp [deficit]

theorem deficit_top : A.deficit ⊤ = 0 := by
  apply tendsto_nhds_unique (A.lim_gap _)
  simpa [div_mul_cancel₀ _ (δpos _).ne'] using A.lim_gap_top_div.mul limδ

end Weather
end OAI.Optimization.Langlands.Thermal
