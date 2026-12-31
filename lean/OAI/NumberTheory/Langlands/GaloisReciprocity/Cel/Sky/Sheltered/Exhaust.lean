module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Shelter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Calm

/-! Exhaust all the legs, caps and widths. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {D : Ports C} {E : (TimeGroup K → ℝ) → ℝ≥0∞}

theorem Sheltered.slope (h : Sheltered l D E) : Slope l D E := by
  let X := Finset ℤ × ℝ × ℕ
  have : (atTop.curry (atTop.curry atTop) : Filter X).NeBot := by
    constructor
    intro h
    have h' : ∀ᶠ _x in (atTop.curry (atTop.curry atTop) : Filter X), False := by simp [h]
    obtain ⟨_,k⟩ := (eventually_curry_iff.mp h').exists
    obtain ⟨_,k'⟩ := (eventually_curry_iff.mp k).exists
    exact k'.exists.choose_spec
  let p := Ultrafilter.of (atTop.curry (atTop.curry atTop) : Filter X)
  let I (x : X) := x.1 ∪ {0, 1}
  let A₀ (r : ℝ) : Amp := ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left ..)⟩
  let A (x : X) := A₀ x.2.1
  let n (x : X) := max 2 x.2.2
  have hI (x) : 1 < (I x).card := by
    apply lt_of_lt_of_le _ (Finset.card_le_card (Finset.subset_union_right (s₁ := x.1)))
    simp
  choose u hu using fun x => h (I x) (hI x) (A x) (n x) (le_max_left ..)
  have leg (J) : ∀ᶠ x in (p : Filter X), J ⊆ I x := by
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    exact eventually_curry_iff.mpr ((eventually_ge_atTop J).mono fun _ hi =>
      Eventually.of_forall fun _ => hi.trans Finset.subset_union_left)
  have cap (R) : ∀ᶠ x in (p : Filter X), R ≤ (A x).val := by
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    exact eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
      eventually_curry_iff.mpr ((eventually_ge_atTop R).mono fun _ hr =>
        Eventually.of_forall fun _ => hr.trans (le_max_right ..)))
  have width (R : Finset ℤ → Amp → ℝ) :
      ∀ᶠ x in (p : Filter X), R (I x) (A x) < n x := by
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    refine eventually_curry_iff.mpr (Eventually.of_forall fun J =>
      eventually_curry_iff.mpr (Eventually.of_forall fun r => ?_))
    obtain ⟨k, hk⟩ := exists_nat_gt (R (I (J,r,0)) (A (J,r,0)))
    exact (eventually_ge_atTop k).mono fun i hi =>
      lt_of_lt_of_le hk (Nat.cast_le.mpr (hi.trans (le_max_right ..)))
  have room (v) := width (fun I A => capacity (D.e v) A I)
  have fits (v) (f : Profile K) :
      ∀ᶠ x in (p : Filter X), Fits (D.e v) (A x) (I x) f := by
    obtain ⟨J,R,hf⟩ := exists_fit (D.e v) f
    filter_upwards [leg J, cap R] with x hi ha
    exact hf _ _ hi ha
  choose m hm using fun v => exists_weak p (fun x => u x v)
  have spans (v) (J : Finset ℤ) :
      ∀ᶠ x in (p : Filter X), Spans l (D.links v) J (u x v) := by
    filter_upwards [room v, leg J] with x hv hj
    exact ((hu x).spans v hv).mono hj
  refine ⟨m, fun v => spans_univ fun J => spans_limit (hm v) (spans v J), ?_⟩
  intro f g rf rg s J
  have ht : Tendsto (fun x => ∑ v ∈ s, D.wt v * toll (u x v) (J v) f g)
      (p : Filter X) (𝓝 (∑ v ∈ s, D.wt v * toll (m v) (J v) f g)) :=
    tendsto_finsetSum s fun v _ => (toll_limit (hm v) (spans v (J v))).const_mul _
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add (ENNReal.tendsto_ofReal ht))
    tendsto_const_nhds ?_
  filter_upwards [width (fun _ _ => (f ⊔ g).mass),
    s.eventually_all.mpr (fun v _ => (room v).and ((fits v f).and (fits v g))),
    s.eventually_all.mpr (fun v _ => leg (J v))] with x hx hv hj
  exact ((hu x).pays f g rf rg hx s hv).mono (Finset.sum_le_sum fun v hvs =>
    mul_le_mul_of_nonneg_left (toll_mono (hj v hvs)) (D.nonneg _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
