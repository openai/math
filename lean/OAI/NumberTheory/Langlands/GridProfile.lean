module

public import OAI.NumberTheory.Langlands.JGrid.LowerSum
public import OAI.NumberTheory.Langlands.JordanStrip
public import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps
public import OAI.NumberTheory.Langlands.Profile.Mass

/-! Step profiles on a Jordan grid. Lower approximation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace Profile

variable {ι : Type*} [Fintype ι] (q : ι → Profile G)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
open Function

variable {s : ι → Set (TimeGroup G)}

theorem sum_apply_of_mem (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hq : ∀ i, support (q i) ⊆ s i) {i x} (hx : x ∈ s i) :
    (∑ j, q j) x = q i x := by
  rw [sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  exact fun j _ h ↦ by_contradiction fun hn ↦ disjoint_left.mp (hd h) (hq j hn) hx

theorem sum_apply_of_notMem (hq : ∀ i, support (q i) ⊆ s i) {x} (hx : ∀ i, x ∉ s i) :
    (∑ j, q j) x = 0 := by
  rw [sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by_contradiction fun hn ↦ hx j (hq j hn)

theorem sum_eq_sup (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hq : ∀ i, support (q i) ⊆ s i) : ∑ i, q i = Finset.univ.sup q := by
  refine le_antisymm (fun x ↦ ?_)
    (Finset.sup_le fun i hi ↦ Finset.single_le_sum (fun _ _ ↦ bot_le) hi)
  by_cases h : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := h
    rw [sum_apply_of_mem q hd hq hi]
    exact (show q i ≤ Finset.univ.sup q from Finset.le_sup (Finset.mem_univ i)) x
  · push Not at h
    rw [sum_apply_of_notMem q hq h]
    exact nonneg_apply _ _

theorem lowerSemicontinuous_sum (hq : ∀ i, LowerSemicontinuous (q i)) :
    LowerSemicontinuous (∑ i, q i : Profile G) :=
  Finset.sum_induction q (fun f ↦ LowerSemicontinuous f)
    (fun _ _ h h' ↦ h.add h') lowerSemicontinuous_const (fun i _ ↦ hq i)

theorem support_strip_subset {u : Set (TimeGroup G)} (hu : MeasurableSet u)
    (hc : IsCompact (closure u)) (a : ℝ≥0) :
    support (strip hu hc a) ⊆ u :=
  support_indicator_subset

end Profile

namespace JGrid

variable (D : JGrid (kappa G))

/-- Single strip on the core. -/
def strip (i : D.ι) : ℝ≥0 → Profile G :=
  Profile.strip (D.jordanSet_core i).measurableSet (D.jordanSet_core i).isCompact_closure

/-- Step profile on cores. -/
def profile (c : D.ι → ℝ≥0) : Profile G := ∑ i, D.strip i (c i)

variable (c : D.ι → ℝ≥0)

theorem coe_profile : (D.profile c).toFun = D.step (fun i ↦ (c i : ℝ)) := by
  funext x
  rw [profile, Profile.sum_apply]; rfl

theorem profile_apply_of_mem {x i} (h : x ∈ D.core i) : D.profile c x = c i := by
  rw [coe_profile, D.step_of_mem _ h]

theorem profile_apply_of_notMem {x} (h : ∀ i, x ∉ D.core i) : D.profile c x = 0 := by
  rw [coe_profile, D.step_of_notMem _ h]

theorem profile_eq_sup : D.profile c = Finset.univ.sup (fun i ↦ D.strip i (c i)) :=
  Profile.sum_eq_sup _ D.disjoint_core (fun _ ↦ Profile.support_strip_subset ..)

theorem mass_profile :
    (D.profile c).mass = ∑ i, (kappa G).real (D.core i) * c i := by
  rw [profile, Profile.mass_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Profile.mass_strip ..

theorem jordan_profile : (D.profile c).Jordan :=
  Profile.Jordan.sum fun i _ ↦ Profile.jordan_strip (D.jordanSet_core i) _

theorem lowerSemicontinuous_profile : LowerSemicontinuous (D.profile c) :=
  Profile.lowerSemicontinuous_sum _ fun i ↦ Profile.lowerSemicontinuous_strip (D.isOpen_core i) _

theorem Fine.profile_minorant {D : ℕ → JGrid (kappa G)} (hD : Fine D)
    {f : Profile G} (hf : ∀ᵐ x ∂kappa G, LowerSemicontinuousAt f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c, (D n).profile c ≤ f ∧ dist ((D n).profile c) f < ε ∧
      ∀ i, c i ≠ 0 → ∀ x ∈ closure ((D n).cell i), c i < f x := by
  let P (n) (i : (D n).ι) (a : ℝ≥0) := ∀ x ∈ closure ((D n).cell i), a < f x
  have h : ∀ᵐ x ∂kappa G, ∀ b : ℝ≥0, b < f x → ∀ᶠ n in atTop,
      ∀ i, x ∈ (D n).core i → ∃ c, b < c ∧ P n i c := by
    filter_upwards [hf] with x hx b hb
    obtain ⟨a, ha, ha'⟩ := exists_between hb
    filter_upwards [hD.eventually_subset (s := {y | a < f y})
      (lowerSemicontinuousAt_iff.mp hx a ha')] with n hn i hi
    exact ⟨⟨a, b.2.trans ha.le⟩, ha, fun _ hy ↦ hn i hi hy⟩
  filter_upwards [hD.lower_sum f.integrable P h hε] with n hn
  obtain ⟨c, hc, hc'⟩ := hn
  have hle : (D n).profile c ≤ f := by
    intro x
    by_cases hx : ∃ i, x ∈ (D n).core i
    · obtain ⟨i, hi⟩ := hx
      rw [profile_apply_of_mem _ _ hi]
      by_cases h : c i = 0
      · simp [h]
      · exact (hc i h x (subset_closure ((D n).core_subset _ hi))).le
    · rw [profile_apply_of_notMem _ _ (not_exists.mp hx)]
      exact f.nonneg_apply _
  refine ⟨c, hle, ?_, hc⟩
  rw [Profile.dist_of_le hle, mass_profile]
  change f.mass - ε < _ at hc'
  linarith

end JGrid

end OAI.NumberTheory.Langlands
