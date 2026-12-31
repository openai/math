module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Mesh

/-! Transfer of additive upper exhaustion to *every* geometric mesh. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tartan

open Filter Topology Set MeasureTheory

/-!
A witness to exhaustion at tolerance ε may have masks crossing many mesh cells.
One doesn't need the mesh to refine the witness eventually. Compare with the
common refinement; *away* from boundaries cells stay intact. The measure of
the crossing cells tends to zero, so a bound proportional to measure suffices.

Only a scalar lemma. We won't need e.g. monotonicity under subdivision of our
scalar sums, though that would make sense too in application to diagonal images.
-/

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  {Ω : Jordan μ}

open scoped Classical

private def fits (q : Finpartition Ω) (a : Jordan μ) := ∃ b ∈ q.parts, a ≤ b

private def crosses (p q : Finpartition Ω) : Finset (Jordan μ) :=
  p.parts.filter fun a => ¬ fits q a

private def cuff (p q : Finpartition Ω) := (crosses p q).sup id

private theorem mem_cuff {x : X} {p q : Finpartition Ω} :
    x ∈ cuff p q ↔ ∃ a ∈ p.parts, ¬ fits q a ∧ x ∈ a := by
  simp [cuff, crosses, and_assoc]

private theorem cuff_mono (q : Finpartition Ω) {p r} (h : p ≤ r) :
    cuff p q ≤ cuff r q := by
  intro x hx
  obtain ⟨a, ha, bad, xa⟩ := mem_cuff.mp hx
  obtain ⟨b, hb, le⟩ := h ha
  exact mem_cuff.mpr ⟨b, hb, fun ⟨c, hc, bc⟩ => bad ⟨c, hc, le.trans bc⟩, le xa⟩

variable [IsFiniteMeasureOnCompacts μ]

private theorem cuff_limit [T1Space X] {π : ℕ → Finpartition Ω}
    (h : Mesh π) (q : Finpartition Ω) :
    Tendsto (fun n => μ.real (cuff (π n) q)) atTop (𝓝 0) := by
  let c (n) : Set X := cuff (π n) q
  have cm : Antitone c := fun _ _ le => cuff_mono q (h.nested le)
  have null : μ (⋂ n, c n) = 0 := by
    apply measure_mono_null _ (measure_iUnion_null (fun b : q.parts => b.val.isJordan.null))
    intro x hx
    have hx' n := mem_cuff.mp (mem_iInter.mp hx n)
    have xΩ : x ∈ Ω := by
      obtain ⟨a, ha, -, xa⟩ := hx' 0
      exact (π 0).le ha xa
    obtain ⟨b, ⟨hb, xb⟩, -⟩ := Jordan.mem_part q xΩ
    refine mem_iUnion.mpr ⟨⟨b, hb⟩, subset_closure xb, fun hi => ?_⟩
    obtain ⟨n, hn⟩ := (h.localizes (mem_interior_iff_mem_nhds.mp hi)).exists
    obtain ⟨a, ha, bad, xa⟩ := hx' n
    exact bad ⟨b, hb, hn a ha xa⟩
  have t := tendsto_measure_iInter_atTop
    (fun n => (cuff (π n) q).measurableSet.nullMeasurableSet) cm
    ⟨0, (cuff _ _).finite⟩
  rw [null] at t
  have u := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at u
  exact u

private theorem tail (p q : Finpartition Ω) (w : Jordan μ → ℝ) (K : ℝ)
    (w0 : ∀ a ≠ ⊥, 0 ≤ w a) (hw : ∀ a, w a ≤ μ.real a * K) :
    ∑ a ∈ p.parts, w a ≤
      (∑ a ∈ (p ⊓ q).parts, w a) + μ.real (cuff p q) * K := by
  rw [← Finset.sum_filter_add_sum_filter_not p.parts (fits q)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun a ha _ => w0 a ((p ⊓ q).ne_bot ha))
    intro a ha
    obtain ⟨ha', b, hb, le⟩ := Finset.mem_filter.mp ha
    rw [Finpartition.parts_inf]
    exact Finset.mem_erase.mpr ⟨p.ne_bot ha', Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha', hb⟩, inf_eq_left.mpr le⟩⟩
  · refine (Finset.sum_le_sum (s := crosses p q) (fun a _ => hw a)).trans_eq ?_
    have hm := (Jordan.maskAdd_real μ).sum (s := crosses p q) (x := id)
      (fun _ ha _ hb => p.disjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)
    rw [← Finset.sum_mul]
    exact congrArg (· * K) hm

/-- A bounded nonnegative cell contribution. Suppose every partition sum has the
same upper bound, attained in the limit over all refinements. Then on every nested
geometric mesh the deficit to this bound still tends to zero. -/
theorem transfer [T1Space X] {π : ℕ → Finpartition Ω}
    (h : Mesh π) (v : Jordan μ → ℝ) (K total : ℝ)
    (v0 : ∀ a, 0 ≤ v a) (hv : ∀ a ≠ ⊥, v a ≤ μ.real a * K) :
    let d (p : Finpartition Ω) := total - ∑ a ∈ p.parts, v a
    (∀ p, 0 ≤ d p) → Tendsto d atBot (𝓝 0) → Tendsto (fun n => d (π n)) atTop (𝓝 0) := by
  intro d d0 td
  let w (a : Jordan μ) := μ.real a * K - v a
  have formula (p) :
      d p = (total - μ.real Ω * K) + ∑ a ∈ p.parts, w a := by
    simp only [d, w, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hm : ∑ a ∈ p.parts, μ.real a = μ.real Ω :=
      (Jordan.maskAdd_real μ).sum_parts p
    rw [hm, ← add_sub_assoc, sub_add_cancel]
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun n => hb.trans_le (d0 _), ?_⟩
  intro ε he
  obtain ⟨q, hq⟩ := eventually_atBot.mp (td.eventually (gt_mem_nhds (half_pos he)))
  have c : Tendsto (fun n => μ.real (cuff (π n) q) * K) atTop (𝓝 0) := by
    simpa using (cuff_limit h q).mul_const K
  filter_upwards [c.eventually (gt_mem_nhds (half_pos he))] with n hn
  refine lt_of_le_of_lt ?_ ((add_lt_add (hq (π n ⊓ q) inf_le_right) hn).trans_eq (add_halves ε))
  rw [formula, formula, add_assoc]
  exact add_le_add le_rfl (tail _ _ w K
    (fun a ha => sub_nonneg.mpr (hv a ha))
    (fun a => sub_le_self _ (v0 a)))

end OAI.NumberTheory.Langlands.LatticeModifications.Tartan
