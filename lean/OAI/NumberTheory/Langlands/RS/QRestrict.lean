module

public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Restriction of quotient Haar to a saturation and pushforward

Key lemma coming from truncating an adelic quotient integral and projecting to
finitely many factors.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RS

variable {G H G' H' : Type*} [Group G] [Group H] [Group G'] [Group H']

/-- Saturate `s` by left translations from `H`. -/
def leftSat (i : H →* G) (s : Set G) : Set G :=
  {g | ∃ h : H, i h * g ∈ s}

theorem subset_leftSat (i : H →* G) (s : Set G) : s ⊆ leftSat i s :=
  fun _ hg => ⟨1, by simpa using hg⟩

theorem isOpen_leftSat [TopologicalSpace G] [ContinuousMul G]
    (i : H →* G) {s : Set G} (hs : IsOpen s) :
    IsOpen (leftSat i s) := by
  rw [leftSat, ofPred_exists]
  exact isOpen_iUnion fun _ => hs.preimage (continuous_const.mul continuous_id)

variable [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace G'] [MeasurableSpace H']
  [MeasurableMul₂ G'] [MeasurableMul H] [MeasurableMul H']

/-- Suppose we can restrict to a subgroup of `G` and map the restricted measures to
`G'`, `H'` compatibly. Then the quotient Haar integration too restricts (to
the saturation) and pushes forward. -/
theorem isQHaar_map_restrict
    {i : H →* G} {i' : H' →* G'}
    {dh : Measure H} {dg ν : Measure G} {dh' : Measure H'} {dg' : Measure G'}
    [dh.IsMulRightInvariant] [dh'.IsMulRightInvariant] [SFinite dh']
    (hν : IsQHaar i dh dg ν)
    (hi : Measurable i) (hi' : Measurable i')
    (p : G →* G') (q : H →* H')
    (compat : ∀ h, p (i h) = i' (q h))
    (hp : Measurable p) (hq : Measurable q)
    (A : Subgroup G)
    (hA : MeasurableSet (A : Set G)) (hs : MeasurableSet (leftSat i A))
    (pg : (dg.restrict (A : Set G)).map p = dg')
    (qh : (dh.restrict (i ⁻¹' (A : Set G))).map q = dh') :
    IsQHaar i' dh' dg' ((ν.restrict (leftSat i A)).map p) := by
  constructor
  intro f hf
  let F := (A : Set G).indicator (fun g => f (p g))
  let M (g : G) := ∫⁻ h, F (i h * g) ∂dh
  let M' (g : G') := ∫⁻ h, f (i' h * g) ∂dh'
  have meas : Measurable M' :=
    Measurable.lintegral_prod_right (hf.comp ((hi'.comp measurable_snd).mul measurable_fst))

  have inv (h : H) (g) : M (i h * g) = M g := by
    simpa only [M, map_mul, mul_assoc] using
      lintegral_mul_right_eq_self (μ := dh) (fun x => F (i x * g)) h
  have inv' (h : H') (g) : M' (i' h * g) = M' g := by
    simpa only [M', map_mul, mul_assoc] using
      lintegral_mul_right_eq_self (μ := dh') (fun x => f (i' x * g)) h
  have onA (g : G) (hg : g ∈ A) : M g = M' (p g) := by
    unfold M M'
    have mh : Measurable (fun h => f (i' h * p g)) :=
      hf.comp (hi'.mul measurable_const)
    rw [← qh, lintegral_map mh hq, ← lintegral_indicator (hA.preimage hi)]
    refine lintegral_congr fun h => ?_
    by_cases hh : i h ∈ A
    · rw [indicator_of_mem (show h ∈ i ⁻¹' (A : Set G) from hh)]
      unfold F
      rw [indicator_of_mem (show _ ∈ (A : Set G) from A.mul_mem hh hg), map_mul, compat]
    · rw [indicator_of_notMem (show h ∉ i ⁻¹' (A : Set G) from hh)]
      exact indicator_of_notMem (show i h * g ∉ (A : Set G) from
        (A.mul_mem_cancel_right hg).not.mpr hh) _

  rw [← pg, lintegral_map hf hp, ← lintegral_indicator hA]
  change (∫⁻ g, F g ∂dg) = ∫⁻ g, M' g ∂_
  have hF : Measurable F := (hf.comp hp).indicator hA
  rw [hν.lintegral hF, lintegral_map meas hp, ← lintegral_indicator hs]
  refine lintegral_congr fun g => ?_
  change M g = _
  by_cases hg : g ∈ leftSat i A
  · rw [indicator_of_mem hg]
    obtain ⟨h, hh⟩ := hg
    rw [← inv h, onA _ hh, map_mul, compat, inv']
  · rw [indicator_of_notMem hg]
    have hzero (h : H) : F (i h * g) = 0 :=
      indicator_of_notMem (fun hh => hg ⟨h, hh⟩) _
    simp [M, hzero]

end OAI.NumberTheory.Langlands.RS
