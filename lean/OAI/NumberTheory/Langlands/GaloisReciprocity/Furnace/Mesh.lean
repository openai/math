module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Positive
public import OAI.MeasureTheory.Langlands.Accrues
public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Choosing a low-cost mesh
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

namespace Mesh

open MeasureTheory.Langlands

def node (n i : ℕ) : ℝ := i * (n : ℝ)⁻¹
variable {n : ℕ}
def stripe (i : Fin n) : Set ℝ := Ioc (node n i.val) (node n (i.val+1))

abbrev μ (i : Fin n) := volume.restrict (stripe i)

variable [NeZero n]

omit [NeZero n] in
theorem mono_node : Monotone (node n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem sub (i : Fin n) : stripe i ⊆ Ioc (0:ℝ) 1 := by
  have := mono_node (n := n) (show i.val+1 ≤ n from i.isLt)
  apply Ioc_subset_Ioc
  · unfold node; positivity
  · simpa [node] using this

omit [NeZero n] in
theorem mass (i : Fin n) : (μ i).real univ = (n : ℝ)⁻¹ := by
  rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, stripe,
    Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr (mono_node (by omega)))]
  simp [node,add_mul]

theorem sum : (∑ i : Fin n, μ i) = unitVol := by
  let r (k : ℕ) := volume.restrict (Ioc (node n k) (node n (k+1)))
  change (∑ i : Fin n, r i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have h (k : ℕ) : ∑ i ∈ Finset.range k, r i =
      volume.restrict (Ioc (node n 0) (node n k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioc_eq_Ioc
        (mono_node (Nat.zero_le k)) (mono_node k.le_succ)]
      exact (Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc).symm
  simpa [node,unitVol] using h n

theorem choose {f : ℝ → EReal} {v : EReal} (h : Accrues unitVol f v)
    (hn : ∀ t, 0 ≤ f t) {r : ℝ} (hr : v ≤ r) :
    ∃ t c : Fin n → ℝ, (∀ i, t i ∈ stripe i) ∧ (∀ i, f (t i) ≤ c i) ∧
      (FinLaw.unif _).expect c ≤ r := by
  let a (i : Fin n) : EReal := ↑(∫⁻ t, (f t).toENNReal ∂μ i)
  have ha (i : Fin n) : Accrues (μ i) f (a i) :=
    Accrues.of_nonneg (h.lower.1.mono_measure (Measure.restrict_mono (sub i) le_rfl))
      (ae_of_all _ hn)
  have full : ∑ i, a i = v := by
    rw [← sum (n := n)] at h
    exact (Accrues.finsetSum_measure _ (fun i _ => ha i)).unique h
  let c (i : Fin n) := (n:ℝ) * (a i).toReal
  have one (i : Fin n) : a i = ↑((n:ℝ)⁻¹ * c i) := by
    have lt : a i < ⊤ := calc
      _ ≤ ∑ i, a i :=
        Finset.single_le_sum (fun j _ => (ha j).nonneg hn) (Finset.mem_univ i)
      _ = v := full
      _ < ⊤ := hr.trans_lt (EReal.coe_lt_top r)
    simpa [c, ← mul_assoc] using
      (EReal.coe_toReal lt.ne (ha i).ne_bot).symm
  have ok (i : Fin n) : ∃ t ∈ stripe i, f t ≤ c i := by
    have fin : IsFiniteMeasure (μ i) := by unfold μ stripe; infer_instance
    have nz : μ i ≠ 0 := fun e => by simpa [e,NeZero.ne n] using (mass i).symm
    apply (ha i).exists_le nz (ae_restrict_mem measurableSet_Ioc)
    exact le_of_eq (by rw [mass]; exact one i)
  choose t ht he using ok
  refine ⟨t,c,ht,he,EReal.coe_le_coe_iff.mp ?_⟩
  let g : ℝ →+ EReal := ⟨⟨_,EReal.coe_zero⟩, EReal.coe_add⟩
  have map (s : Fin n → ℝ) : ((∑ i, s i : ℝ) : EReal) = ∑ i, ↑(s i) := map_sum g _ _
  simpa only [FinLaw.expect_univ, FinLaw.unif_apply, Nat.card_eq_fintype_card, Fintype.card_fin,
    map, ← one] using full.le.trans hr

theorem discrepancy {t : Fin n → ℝ} (ht : ∀ i, t i ∈ stripe i)
    {f : ℝ → ℝ} {x : ℝ} (h : AddsTo unitVol f x) (hm : Antitone f) :
    |x - (FinLaw.unif _).expect (fun i => f (t i))| ≤ (n:ℝ)⁻¹ * (f 0 - f 1) := by
  let g := f ∘ node n
  have hi (i : Fin n) := h.integrable.mono_measure (Measure.restrict_mono (sub i) le_rfl)
  rw [← h.eq, ← sum (n := n), integral_finsetSum_measure (fun i _ => hi i),
    FinLaw.expect_univ, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin n, (n:ℝ)⁻¹ * (g i.val - g (i.val+1)) := ?_
    _ = _ := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => g i - g (i+1)),
        Finset.sum_range_sub']
      simp [g,node]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [FinLaw.unif_apply, Nat.card_eq_fintype_card, Fintype.card_fin, ← mass i]
  have fin : IsFiniteMeasure (μ i) := by unfold μ stripe; infer_instance
  let u := AddsTo.of_integrable (hi i)
  have ae : ∀ᵐ z ∂μ i, z ∈ stripe i := ae_restrict_mem measurableSet_Ioc
  have lo := (AddsTo.const (μ i) (g (i.val+1))).mono_ae u (ae.mono fun _ hz => hm hz.2)
  have hi' := u.mono_ae (AddsTo.const (μ i) (g i.val)) (ae.mono fun _ hz => hm hz.1.le)
  rw [mul_sub, abs_sub_le_iff]
  exact ⟨sub_le_sub hi' (mul_le_mul_of_nonneg_left (hm (ht i).2) measureReal_nonneg),
    sub_le_sub (mul_le_mul_of_nonneg_left (hm (ht i).1.le) measureReal_nonneg) lo⟩

end Mesh
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
