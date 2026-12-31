module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Color
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lift
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Fits.Pages

/-! Contact passes to Borel profiles by fixed marginals. -/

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
  {l : Label K C} {e A : Amp} {I : Finset ℤ}
  {L : Lens l e A I} {f g : Profile K} {u v : ℕ → Page C A}

private def readAge (l : Label K C) (u : Page C A) (i : ℤ) (t : Tape e K) :=
  u (l.stamp (lane i t))

private def atom (l : Label K C) (u v : Page C A) (i j : ℤ) (t : Tape e K) : ℝ :=
  contact e i j t.1.val * dif (readAge l u i t) (readAge l v i t) *
    dif (readAge l v j t) (readAge l u j t)

private lemma atom_cont {u v : Page C A} {i j : ℤ} :
    Continuous (atom (e := e) l u v i j) := by unfold atom dif readAge; fun_prop

variable {μ : ProbabilityMeasure (Tape e K)}

private lemma expand (u v : Page C A) :
    e.val * ∫ t, play I u v (stampTape l t) ∂μ.toMeasure =
      ∑ i ∈ I, ∑ j ∈ I, e.val * ∫ t, atom l u v i j t ∂μ.toMeasure := by
  have eq (t : Tape e K) : play I u v (stampTape l t) =
      ∑ i ∈ I, ∑ j ∈ I, atom l u v i j t := by
    change (∑ i : I, ∑ j : I, atom l u v i.val j.val t) = _
    rw [← I.sum_coe_sort (fun i => ∑ j ∈ I, atom l u v i j t)]
    refine Finset.sum_congr rfl fun i _ => I.sum_coe_sort (fun j => atom l u v i.val j t)
  simp_rw [eq]
  have int (i j) : Integrable (atom l u v i j) μ.toMeasure :=
    atom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum I (fun j _ => int i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum I (fun j _ => int i j), Finset.mul_sum]

variable (h : Spans l L.J I μ)

include h

private lemma read_limit (hu : ∀ᵐ x ∂kappa K,
      Tendsto (fun n => clip l e I (u n) x) atTop (𝓝 (f x))) {i} (hi : i ∈ I) :
    ∀ᵐ t ∂μ.toMeasure, Tendsto (fun n => (readAge l (u n) i t).val) atTop (𝓝 (f (lane i t))) := by
  have p : ∀ᵐ x ∂μ.toMeasure.map (lane i),
      Tendsto (fun n => (u n (l.stamp x)).val) atTop (𝓝 (f x)) := by
    rw [h.lane_eq i hi]
    filter_upwards [laneLaw_ac.ae_le hu, laneLaw_ae] with x h₁ h₂
    simpa only [clip_apply, ite_eq_left (band_box hi h₂)] using h₁
  exact ae_of_ae_map lane_cont.measurable.aemeasurable p

private lemma expand_limit (hu : ∀ᵐ x ∂kappa K,
      Tendsto (fun n => clip l e I (u n) x) atTop (𝓝 (f x)))
    (hv : ∀ᵐ x ∂kappa K, Tendsto (fun n => clip l e I (v n) x) atTop (𝓝 (g x))) :
    Tendsto (fun n => e.val * ∫ t, play I (u n) (v n) (stampTape l t) ∂μ.toMeasure)
      atTop (𝓝 (toll μ I f g)) := by
  simp_rw [expand]
  unfold toll choir duet
  refine tendsto_finsetSum I fun i hi => tendsto_finsetSum I fun j hj => Tendsto.const_mul _ ?_
  let b := fun t : Tape e K => contact e i j t.1.val * A.val * A.val
  have cb : Continuous b := by unfold b; fun_prop
  refine tendsto_integral_of_dominated_convergence b (fun _ => atom_cont.aestronglyMeasurable)
    (cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_
  · intro n
    refine Eventually.of_forall fun t => ?_
    have hc := (contact_pos e i j t.1.val).le
    have hd (x y : Level A) : ‖dif x y‖ ≤ A.val := by
      rw [dif, Real.norm_of_nonneg (le_max_right _ _ : 0 ≤ dif x y)]
      exact max_le ((sub_le_self _ y.property.1).trans x.property.2) A.pos.le
    rw [atom, norm_mul, norm_mul, Real.norm_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd _ _) hc) (hd _ _)
      (norm_nonneg _) (mul_nonneg hc A.pos.le)
  · filter_upwards [read_limit h hu hi, read_limit h hu hj,
      read_limit h hv hi, read_limit h hv hj] with t ai aj bi bj
    rw [Profile.sub_apply, Profile.sub_apply]
    exact (((ai.sub bi).max tendsto_const_nhds).const_mul _).mul
      ((bj.sub aj).max tendsto_const_nhds)

omit h in
theorem Color.witness {m} (hc : Color L m) :
    ∃ μ, Spans l L.J I μ ∧ ∀ H, L.long ≤ H → Score (e := e) l A I (L.fee H) μ := by
  obtain ⟨μ,h,hb⟩ := hc.lift
  refine ⟨μ,h, fun H hH f g hf hg rf rg => ?_⟩
  obtain ⟨u,hu⟩ := hf.pages rf
  obtain ⟨v,hv⟩ := hg.pages rg
  have lu := Profile.tendsto_of_dominated _ hu (Eventually.of_forall fun _ => (clip_fits _).le)
  have lv := Profile.tendsto_of_dominated _ hv (Eventually.of_forall fun _ => (clip_fits _).le)
  exact tendsto_nhds_unique (((L.continuous_fee H).tendsto _).comp (lu.prodMk_nhds lv))
    ((expand_limit h hu hv).congr (fun n => (hb H hH (u n) (v n)).symm))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
