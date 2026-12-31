module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Beat

/-! # Sparse beat to limiting quotes -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Filter
open scoped Topology

lemma compress {P : ℚ → ℝ → Prop} {v : ℝ}
    (h : ∀ (N : ℚ) (δ : ℝ), 0 < δ → ∃ n > N, ∃ u, P n u ∧ dist u v < δ) :
    ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 v) ∧ ∃ᶠ n : ℚ in atTop, P n (f n) := by
  choose n hn y hy using fun i : ℕ => h i (1 / (i + 1)) (by positivity)
  have conv := tendsto_atTop_mono (fun i => (hn i).le) tendsto_natCast_atTop_atTop
  obtain ⟨φ,inc,inc'⟩ := strictMono_subseq_of_tendsto_atTop conv
  let q (i : ℕ) := (n (φ i) : ℝ)
  have iq : StrictMono q := fun _ _ h => by unfold q; exact_mod_cast inc' h
  refine ⟨Function.extend q (y ∘ φ) (fun _ => v), ?_, frequently_atTop.mpr ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨I,b⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop).eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (q I)] with x hx
    by_cases hr : x ∈ range q
    · obtain ⟨i,rfl⟩ := hr
      rw [iq.injective.extend_apply]
      exact (hy (φ i)).2.trans (b i (iq.le_iff_le.mp hx))
    · rw [Function.extend_apply']
      · simpa
      exact hr
  · intro a
    obtain ⟨i,hi⟩ := ((conv.comp inc.tendsto_atTop).eventually (eventually_ge_atTop a)).exists
    exact ⟨_,hi, (iq.injective.extend_apply _ _ i).symm ▸ (hy (φ i)).1⟩

open Exchange.Glacier Supply PIT Emission DG

private lemma distortion {r : ℕ} {C n s ε : ℝ}
    (φ : ℂ →L[ℝ] ℝ) {big low w : ℂ}
    (np : 0 < n) (sp : 0 < s) (hC : 0 < C)
    (sn : s ≤ ε*n)
    (b : |φ low| ≤ C * s^r)
    (e : big - low = ((n : ℂ)^r - (s : ℂ)^r)*w) :
    dist (φ big / n^r) (φ w) ≤ (C + |φ w|) * ε^r := by
  have d : φ big - φ low = (n^r - s^r) * φ w := by
    rw [← map_sub, e, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, ← Complex.real_smul, map_smul, smul_eq_mul]
  have nz := pow_pos np r
  rw [Real.dist_eq, div_sub' nz.ne', abs_div, abs_of_pos nz,
    div_le_iff₀ nz, mul_assoc, ← mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le sn r) (by positivity))
  rw [add_mul, show φ big - n^r * φ w = φ low - φ w * s^r by linarith]
  exact (abs_sub _ _).trans (add_le_add b (by rw [abs_mul, abs_of_pos (pow_pos sp r)]))

private lemma tune (C v : ℝ) {r : ℕ} (hr : 0 < r) (N : ℚ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ s : ℚ, 1 < ε*s → N < s) ∧
    ∃ V ∈ 𝓝 v, ∀ u ∈ V, (C + |u|) * ε^r + dist u v < δ := by
  have near : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,v),
      (C + |x.2|) * x.1^r + dist x.2 v < δ ∧ x.1 * N < 1 := by
    apply Eventually.and
    · exact (continuousAt_const.add continuousAt_snd.abs |>.mul
        (continuousAt_fst.pow _) |>.add
        (continuousAt_snd.dist continuousAt_const)).tendsto.eventually
          (gt_mem_nhds (by simpa [zero_pow hr.ne'] using hδ))
    · exact (continuousAt_fst.mul continuousAt_const).tendsto.eventually
        (gt_mem_nhds (by simp))
  rw [nhds_prod_eq] at near
  obtain ⟨A,hA,V,hV,p⟩ := mem_prod_iff.mp near
  obtain ⟨ε,hε,εA⟩ : ∃ ε, 0 < ε ∧ ε ∈ A :=
    Eventually.exists (Eventually.and (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x)
      (mem_nhdsWithin_of_mem_nhds hA))
  refine ⟨ε,hε,?_,V,hV,fun u hu => (@p (ε,u) ⟨εA,hu⟩).1⟩
  intro s hs
  exact_mod_cast lt_of_mul_lt_mul_left
    ((@p (ε,v) ⟨εA,mem_of_mem_nhds hV⟩).2.trans hs) hε.le

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) (c : Seal.Mode)
  (w : (x.scene U F m).seed.Obj)
  (χ : (x.venue U c F m).C.Obj → ℂ)

/-- Threshold independent of the payer pulse. -/
lemma echo_beat (φ : ℂ →L[ℝ] ℝ) (v : ℝ) {r : ℕ} (hr : 0 < r)
    {C : ℝ} (hC : 0 < C) (N : ℚ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V ∈ 𝓝 v,
    ∀ t u, Beat t U F a m c w r χ ε u → φ u ∈ V →
      (∀ n > N, ∀ fee, Quote t U F a m c w χ n fee → |φ fee| ≤ C * (n : ℝ)^r) →
      ∃ n > N, (0 : ℚ) < n ∧ ∃ fee, Quote t U F a m c w χ n fee ∧
        dist (φ fee / (n : ℝ)^r) v < δ := by
  obtain ⟨ε,hε,large,V,hV,near⟩ := tune C v hr N δ hδ
  refine ⟨ε,hε,V,hV,?_⟩
  rintro t u ⟨n,np,ns,big,q,e⟩ hu bd
  refine ⟨n,large n ns,np,big,q,?_⟩
  apply (dist_triangle _ (φ u) _).trans_lt
  apply lt_of_le_of_lt _ (near _ hu)
  apply add_le_add_left
  have np' : (0 : ℝ) < n := by exact_mod_cast np
  rcases e with e | ⟨s,sp,sn,se,low,qs,e⟩
  · have val : big = ((n : ℝ)^r : ℝ) • u := by
      rw [Complex.real_smul, e]
      push_cast
      rfl
    rw [val, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (pow_pos np' r).ne', dist_self]
    positivity
  · apply distortion φ np' (by exact_mod_cast sp) hC se.le (bd _ (large s sn) _ qs)
    push_cast
    exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
