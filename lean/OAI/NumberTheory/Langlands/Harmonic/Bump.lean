module

public import OAI.NumberTheory.Langlands.Harmonic.Criterion
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.SchattenReal

/-!
# Cylindrical approximation for powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open TimeGroup CompactlySupported HeckeLFunctions Schatten

attribute [local instance] InnerProductSpace.complexToReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {H : Harmonic K}

lemma trace_class_real
    (h : ∀ g : C_c(TimeGroup K, ℂ), CylTest g → IsTraceClass (graphOp H g))
    (b : C_c(TimeGroup K, ℝ)) (hb : CylTest b) :
    IsTraceClass (graphOpR H b) := by
  rw [graphOpR_eq,isTraceClass_restrictScalars]
  apply h
  rw [show ⇑(ccOfReal b) = _ from funext (ccOfReal_apply b)]
  exact hb.postcomp Complex.ofRealCLM.contDiff Complex.ofReal_zero

variable [T2Space K] {U : Set (TimeGroup K)}
  (h : ∀ g : C_c(TimeGroup K, ℂ), CylTest g → IsTraceClass (graphOp H g))

include h

/-- Layer cake: approximate a nonnegative profile from below. -/
private lemma below {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (b : CcOn U)
    (hb : 0 ≤ b) (hn : ∀ z, b.val z ≤ (n+2 : ℝ)*δ) :
    ∃ a : CcOn U, 0 ≤ a ∧ a ≤ b ∧ (∀ z, b.val z - a.val z ≤ 2*δ) ∧
      IsTraceClass (graphOpR H a.val) := by
  induction n generalizing b with
  | zero =>
    refine ⟨0,le_rfl,hb,fun z => ?_,?_⟩
    · simpa using hn z
    · simp
  | succ n ih =>
    let S := {z | 2*δ ≤ b.val z}
    let W := {z | δ < b.val z}
    have hs : S ⊆ W := fun _ => lt_of_lt_of_le (by linarith : δ < 2*δ)
    have hw : W ⊆ tsupport b.val := fun _ hz =>
      subset_tsupport _ (ne_of_gt (lt_trans hδ hz))
    obtain ⟨f,hf,hfw,hf',hfS⟩ := exists_cylTest_bump
      (b.val.hasCompactSupport.of_isClosed_subset (isClosed_le continuous_const
        b.val.continuous) (hs.trans hw))
      ((isOpen_lt continuous_const b.val.continuous).mem_nhdsSet.mpr hs)
    let u : CcOn U := ⟨⟨⟨f,hf.continuous⟩,hf.hasCompactSupport⟩,
      (hfw.trans hw).trans b.prop⟩
    let a := δ • u
    have ha : 0 ≤ a := fun z => mul_nonneg hδ.le (hf' z).1
    have hab : a ≤ b := fun z => by
      change δ * f z ≤ b.val z
      by_cases e : f z = 0
      · rw [e,mul_zero]
        exact hb z
      · exact (mul_le_of_le_one_right hδ.le (hf' z).2).trans
          (le_of_lt (hfw (subset_tsupport _ e)))
    have hn' z : b.val z - a.val z ≤ (n+2 : ℝ)*δ := by
      by_cases e : z ∈ S
      · have ef : f z = 1 := hfS.self_of_nhdsSet e
        have hz := hn z
        push_cast at hz
        change b.val z - δ * f z ≤ _
        rw [ef]
        linarith
      · have : b.val z < 2*δ := lt_of_not_ge e
        exact (sub_le_self _ (ha z)).trans (this.le.trans
          (mul_le_mul_of_nonneg_right (by simp) hδ.le))
    obtain ⟨c,hc,hcb,he,ht⟩ := ih (b-a) (sub_nonneg.mpr hab) hn'
    refine ⟨c+a,add_nonneg hc ha,fun z => show c.val z + a.val z ≤ _ from
      le_sub_iff_add_le.mp (hcb z),fun z => ?_,?_⟩
    · change b.val z - (c.val z + a.val z) ≤ _
      rw [add_comm, ← sub_sub]
      exact he z
    · change IsTraceClass (graphOpR H (c.val + δ • u.val))
      rw [map_add,map_smul]
      exact ht.add ((trace_class_real h u.val hf).smul δ)

private lemma approx_pos (hu : IsOpen U) (b : CcOn U) (hb : 0 ≤ b) :
    ∃ d : CcOn U, 0 ≤ d ∧ ∀ ε : ℝ, 0 < ε →
      ∃ a : CcOn U, |b - a| ≤ ε • d ∧ IsTraceClass (graphOpR H a.val) := by
  obtain ⟨f,hf,hfu,hf',hfS⟩ := exists_cylTest_bump b.val.hasCompactSupport
    (hu.mem_nhdsSet.mpr b.prop)
  refine ⟨⟨⟨⟨f,hf.continuous⟩,hf.hasCompactSupport⟩,hfu⟩,
    fun z => (hf' z).1,fun ε he => ?_⟩
  obtain ⟨C,hC⟩ := b.val.hasCompactSupport.exists_bound_of_continuous b.val.continuous
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε/2))
  have : ∀ z, b.val z ≤ (n+2 : ℝ)*(ε/2) := fun z =>
    (le_abs_self _).trans ((hC z).trans
      (((div_lt_iff₀ (half_pos he)).mp hn).le.trans (by gcongr; linarith)))
  obtain ⟨a,ha,hab,e,ht⟩ := below h (half_pos he) n b hb this
  refine ⟨a,fun z => ?_,ht⟩
  change |b.val z - a.val z| ≤ ε * f z
  rw [abs_of_nonneg (sub_nonneg.mpr (hab z))]
  by_cases hz : b.val z = 0
  · rw [hz]
    exact (sub_nonpos.mpr (ha z)).trans (mul_nonneg he.le (hf' z).1)
  · rw [show f z = 1 from hfS.self_of_nhdsSet (subset_tsupport _ hz)]
    linarith [e z]

lemma approximable : H.Approximable := by
  intro U hu b
  obtain ⟨d,hd,hd'⟩ := approx_pos h hu (b⁺) (posPart_nonneg b)
  obtain ⟨c,hc,hc'⟩ := approx_pos h hu (b⁻) (negPart_nonneg b)
  refine ⟨d+c,add_nonneg hd hc,fun ε he => ?_⟩
  obtain ⟨x,hx,tx⟩ := hd' ε he
  obtain ⟨y,hy,ty⟩ := hc' ε he
  refine ⟨x-y,?_,?_⟩
  · rw [smul_add,← posPart_sub_negPart b]
    intro z
    change |(b⁺).val z - (b⁻).val z - (x.val z - y.val z)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hx z) (hy z))
  · change IsTraceClass (graphOpR H (x.val-y.val))
    rw [map_sub]
    exact tx.sub ty

end OAI.NumberTheory.Langlands.Harmonic
