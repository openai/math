module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Long duration length around a single atom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.MeasureTheory Filter TimeGroup

open scoped Pointwise
open Contact

namespace HaloLength

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem fee {μ : Measure (TimeGroup G)} {H : Set (TimeGroup G)}
    {l : ℝ} (hl : 0 ≤ l) {h}
    (hr : μ.restrict H = ENNReal.ofReal l • Measure.dirac h)
    (U : Profile G) (hz : ∀ x ∉ H, U x = 0) :
    U.fee μ = ENNReal.ofReal (l * U h) := by
  rw [Profile.fee,← setLIntegral_eq_of_support_subset (s := H), hr,
    lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul hl]
  intro x hx
  by_contra hn
  exact hx (by simp only [hz x hn,ENNReal.ofReal_zero])

variable {μ : Measure (TimeGroup G)} {m : ℝ}
    {O : ℝ → ℝ → Profile G → Profile G → ℝ} {A B : Profile G}

private theorem around (law : OverlapLaw μ m O)
    {H : Set (TimeGroup G)} (hc : IsCompact H) (hn : 1 ∉ H)
    (hh : ∀ a z, 0 < A a → 0 < B (a*z) → z ∈ H)
    {l : ℝ} (hl : 0 ≤ l) {h} (hr : μ.restrict H = ENNReal.ofReal l • Measure.dirac h)
    (hm : 0 ≤ m) {w : ℝ} (hw : A.mass + B.mass ≤ w)
    {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ a b, 0 < A a → 0 < B b → scale a * (A a + B b) ≤ s)
    (ho : 0 ≤ O w (l*s) A B) :
    O w (l*s) A B = m * (l * A.interaction B h) := by
  let U := Profile.strip hc.measurableSet hc.closure s.toNNReal
  have hu : Caps A B U := by
    intro a z ha hb
    simpa only [U,Profile.coe_strip, Set.indicator_of_mem (hh a z ha hb),
      Real.coe_toNNReal _ hs] using hp a _ ha hb
  have hf : U.fee μ ≤ ENNReal.ofReal (l*s) := by
    rw [fee hl hr _ (fun z hz => by simp [U,hz])]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hl)
    simp only [U,Profile.coe_strip, Set.indicator,Real.coe_toNNReal _ hs]
    split <;> simp [hs]
  have hd : Disjoint (Function.support A) (Function.support B) := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact hn (hh a _ (lt_of_le_of_ne (A.nonneg _) (Ne.symm ha)) (by
      rw [mul_one]; exact lt_of_le_of_ne (B.nonneg _) (Ne.symm hb)))
  refine (ENNReal.ofReal_eq_ofReal_iff ho
    (mul_nonneg hm (mul_nonneg hl (Profile.interaction_nonneg ..)))).mp ?_
  rw [law.at_cap hd hu hw (mul_nonneg hl hs) hf, fee hl hr,
    Profile.crossing_apply, ENNReal.ofReal_mul hm]
  intro z hz
  refine Profile.interaction_eq_zero _ _ (.of_forall (fun a => ?_))
  by_contra! he
  exact hz (hh a z ((A.nonneg _).lt_of_ne he.1.symm) ((B.nonneg _).lt_of_ne he.2.symm))


def strip (v : TimeGroup G) (A B : Profile G) : Set (TimeGroup G) :=
  insert 1 ({v⁻¹} * ((tsupport A.toFun)⁻¹ * tsupport B.toFun))

omit [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compact (v : TimeGroup G) (A B : Profile G) : IsCompact (strip v A B) :=
  (isCompact_singleton.mul (A.hasCompactSupport.inv.mul B.hasCompactSupport)).insert _

theorem length (law : OverlapLaw μ m O) (v h : TimeGroup G)
    (hn : 1 ∉ {h} * strip v A B)
    {l : ℝ} (hl : 0 ≤ l)
    (hr : μ.restrict ({h} * strip v A B) = ENNReal.ofReal l • Measure.dirac h)
    (hm : 0 ≤ m) {w : ℝ} (hw : A.mass + B.mass ≤ w)
    {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ a b, 0 < A a → 0 < B b → scale a * (A a + B b) ≤ s) :
    let k := v * h⁻¹
    let g := O w (l * scale k * s) (A.right k) B
    0 ≤ g → g = (l * scale k) * (m * A.interaction B v) := by
  intro k
  dsimp only
  rw [mul_assoc]
  intro ho
  refine (around law (isCompact_singleton.mul (compact ..)) hn ?_ hl hr hm (by
    rw [Profile.mass_right]; exact hw)
    (mul_nonneg (scale_pos _).le hs) ?_ ho).trans ?_
  · intro a z ha hb
    rw [Profile.right_apply] at ha
    have he : h * (v⁻¹ * ((a*k⁻¹)⁻¹ * (a*z))) = z := by simp [k,mul_assoc]
    rw [← he]
    exact Set.mul_mem_mul rfl (Set.mem_insert_of_mem _ (Set.mul_mem_mul rfl
      (Set.mul_mem_mul (Set.inv_mem_inv.mpr (subset_tsupport _ ha.ne'))
        (subset_tsupport _ hb.ne'))))
  · intro a b ha hb
    rw [Profile.right_apply] at ha ⊢
    have he := mul_le_mul_of_nonneg_left (hp _ _ ha hb) (scale_pos k).le
    rwa [← mul_assoc,scale_mul a,scale_inv k,mul_comm (scale a),
      mul_inv_cancel_left₀ (scale_ne_zero k)] at he
  · have eq : (A.right k).interaction B h = scale k * A.interaction B v := by
      rw [Profile.interaction, ← integral_mul_right_eq_self _ k,
        Profile.interaction, ← integral_const_mul]
      congr 1
      funext a
      rw [scale_mul, Profile.right_apply, mul_inv_cancel_right,mul_assoc a,
        show k * h = v from inv_mul_cancel_right ..]
      ring
    rw [eq]
    ring

end HaloLength
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
