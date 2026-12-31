module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Height
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Height.HeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.TranslatesTheorem.Translates

/-! Applying P7 thick-sample bounds and geometric criterion in sequence. -/

noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology Real PrimeDensity

variable {F : Type} [Field F] [NumberField F] (S : Set (FinPlace F))

private def below : Set Nat.Primes :=
  {p | ∀ v, v.p = p → v.q = p.val → v ∈ S}

private lemma step {t : ℝ} (ht : 2 ≤ t) :
    ((missed (below S) (exp t)).ncard : ℝ) ≤
      (missed (below S) (exp (t-1))).ncard +
        missingMass S t 1 * (2 * (exp t / t)) := by
  classical
  let b := PNT.ideals F
  let Z := Set.Icc (t-1) (t+1)
  let U := (b.window Z).filter fun v =>
    v.q = v.p.val ∧ v ∉ S ∧ (v.q : ℝ) ≤ exp t
  have hk : missed (below S) (exp t) ⊆
      missed (below S) (exp (t-1)) ∪ FinPlace.p '' (U : Set (FinPlace F)) := by
    rintro p ⟨hp, h⟩
    by_cases he : (p.val : ℝ) ≤ exp (t-1)
    · exact Or.inl ⟨he, h⟩
    simp only [below, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨v, rfl, hq, hv⟩ := h
    right
    rw [← hq] at hp he
    refine ⟨v, Finset.mem_filter.mpr ⟨(b.mem_window bddAbove_Icc).mpr ?_, hq, hv, hp⟩, rfl⟩
    have ex : exp (b.L v) = v.q := b.exp_L v
    exact ⟨exp_le_exp.mp ((le_of_not_ge he).trans ex.symm.le),
      (exp_le_exp.mp (ex.le.trans hp)).trans (by linarith)⟩
  have kc : (missed (below S) (exp t)).ncard ≤
      (missed (below S) (exp (t-1))).ncard + U.card :=
    (Set.ncard_le_ncard hk ((missed_finite ..).union (U.finite_toSet.image _))).trans
      ((Set.ncard_union_le ..).trans (by
        gcongr; exact (Set.ncard_image_le U.finite_toSet).trans (by simp)))
  have hk' := (Nat.cast_le (α := ℝ)).mpr kc
  rw [Nat.cast_add] at hk'
  refine hk'.trans (add_le_add le_rfl ?_)
  have ht0 : 0 < t := by linarith
  rw [show (U.card : ℝ) = ∑ _v ∈ U, (1 : ℝ) by simp, missingMass, PNT.Size.mass, Finset.sum_mul]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_ |>.trans' (Finset.sum_le_sum ?_)
  · exact Finset.filter_subset ..
  · intro v _ _
    have := b.L_pos v
    change 0 ≤ (b.L v / _)*_ * _
    split <;> positivity
  · intro v hv
    obtain ⟨hv, hq, hn, hb⟩ := Finset.mem_filter.mp hv
    rw [ite_eq_left ⟨hq, hn⟩, smul_eq_mul, mul_one]
    have := ((b.mem_window bddAbove_Icc).mp hv).1
    calc 1
      _ = (t/2 / exp t) * (2 * (exp t / t)) := by field_simp
      _ ≤ (b.L v / (b.q v : ℝ)) * (2 * (exp t / t)) := by
        have := b.one_lt v
        gcongr
        · linarith
        · linarith
        · exact hb

/-- Vanishing bad mass in fixed-size log windows implies only density-zero
exceptions in the degree-one prime count. We use a geometric-series
barrier instead of an explicit partition into all windows. -/
public lemma primeDensityPlaces_of_missingMass
    (h : ∀ ε > 0, ∀ᶠ t in atTop, missingMass S t 1 ≤ ε) :
    S ∈ primeDensityPlaces F := by
  suffices below S ∈ primeDensity from
    eventually_primeDensityPlaces_iff.mpr this
  let f (t) : ℝ := (missed (below S) t).ncard
  change f =o[atTop] (fun t : ℝ => t / log t)
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (4 : ℝ)).and (h (c/16) (by positivity)))
  have hT4 := (hT T le_rfl).1
  let C := f (exp (T+1))
  have boundAUX (t) (ht : T ≤ t) : f (exp t) ≤ C + c/2*(exp t / t) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t-T)
    induction n generalizing t with
    | zero => simp at hn; linarith
    | succ n ih =>
      have ht0 : 0 < t := by linarith
      by_cases hsmall : t ≤ T+1
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply Nat.cast_le.mpr
        exact Set.ncard_le_ncard
          (fun p h => ⟨h.1.trans (exp_le_exp.mpr hsmall), h.2⟩) (missed_finite ..)
      have hprev := ih (t-1) (by linarith) (by push_cast at hn; linarith)
      have hd : exp (t-1) / (t-1) ≤ 3/4 * (exp t / t) := by
        rw [exp_sub]
        have : 0 < t-1 := by linarith
        field_simp
        nlinarith [add_one_le_exp 1]
      calc f (exp t)
        _ ≤ _ := step S (by linarith : (2 : ℝ) ≤ t)
        _ ≤ (C + c/2*(3/4*(exp t/t))) + (c/16)*(2*(exp t/t)) :=
          add_le_add (hprev.trans (by gcongr)) (by gcongr; exact (hT t ht).2)
        _ = _ := by ring
  have he : Tendsto (fun t : ℝ => exp t / t) atTop atTop := by
    simpa using tendsto_exp_div_pow_atTop 1
  have hev : ∀ᶠ t in atTop, C ≤ c/2*(exp t/t) :=
    ((he.const_mul_atTop (by positivity : 0 < c/2))).eventually
      (eventually_ge_atTop C)
  filter_upwards [eventually_gt_atTop 0,
      tendsto_log_atTop.eventually (hev.and (eventually_ge_atTop T))]
    with x hx hx'
  rw [Real.norm_of_nonneg (by unfold f; positivity)]
  calc f x
    _ ≤ C + c/2*(exp (log x)/log x) := by simpa [exp_log hx] using boundAUX (log x) hx'.2
    _ ≤ c*(x/log x) := by
      apply (add_le_add_left hx'.1 _).trans
      rw [exp_log hx]; exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

namespace GaloisReciprocity.Inverse

open WeightMonodromy Hodge.Weighted

public theorem heightBridge [PeriodRings] [TranslatesTheorem] (h : LT.Height) : Height where
  geometric {p} _ {f} hf hp hi := by
    obtain ⟨C, -, S, hS, hd⟩ := h f hf hp hi
    have hd' := hd 1 (by norm_num) 1
    simp only [Real.rpow_neg_one] at hd'
    have hs : S ∈ primeDensityPlaces ℚ := primeDensityPlaces_of_missingMass S (fun ε hε =>
      (hd'.and (tendsto_inv_atTop_zero.eventually (ge_mem_nhds hε))).mono (fun _ h => h.1.trans h.2))
    apply TranslatesTheorem.geometric hf
    obtain ⟨ι, E, hE, _, he⟩ := hp
    refine ⟨E.map (ι.toRatAlgHom), (E.equivMap _).toLinearEquiv.finiteDimensional, C, ?_⟩
    filter_upwards [hs, he.filter_mono primeDensityPlaces_le_cofinite]
      with v hv hv'
    obtain ⟨x, hx, hxx⟩ := hv'.1
    exact ⟨⟨x, hx, hxx.symm⟩, (hS v hv).2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
