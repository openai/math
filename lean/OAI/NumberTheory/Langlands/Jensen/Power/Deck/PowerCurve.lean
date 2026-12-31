module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.Power.PowerGain
import OAI.NumberTheory.Langlands.TestsBasic
import OAI.NumberTheory.Langlands.Jensen.Power.Barrier
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# From sample tests to center bound

Use two exponential error estimates for tensor words of length
≤ k n, with strike n H in the large and n δ near samples.
Using the barrier and weak subharmonicity get small loss against
a *finite* collection of terminals, independent of n.
Then use expansion and the power gain.

Paper 1 calculus:jensen. Cost base 2 suffices since only one join
is needed (against a fixed tester).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open BLine Rack Filter Topology Set

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

namespace Deck

variable (D : Deck S K) (U : Set (BLine K)) (i : Side)

/-- Including the empty word. -/
def Basic (k : ℕ) (w : K → S A) : Prop :=
  w = (fun _ => 0) ∨ ∃ m ≤ k, D.Phrase m w

/-- Estimate needed on a pair. -/
def Near (k : ℕ) (d : ℝ) (z y : K) : Prop :=
  ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃l h⦄, l ≤ k*n → D.Tune l h →
    ∀ ⦃A⦄ ⦃w : K → S A⦄, D.Basic (k*n) w →
      i.gap (shift (shift (w y) (h y)) (-(i.orient (n*d))))
          (shift (w z) (h z)) ≤ (2^n)⁻¹

structure Control : Prop where
  large (k) : ∃ H > 0, ∀ z, pt z ∈ U → ∀ y, pt y ∈ U → D.Near i k H z y
  small (k : ℕ) {d : ℝ} (hd : 0 < d) (z : K) (hz : pt z ∈ U) :
    ∀ᶠ y in 𝓝 z, D.Near i k d z y

structure Ready : Prop extends D.Control U i where
  harm {h} : h ∈ D.tones → HarmOn U h
  test : SampleTestOn S U D.letters i

variable {D U i}

private lemma test_zero {a : S A}
    (ha : Anchor (pt ⁻¹' U) i (fun _ => 0) a) : ∃ t, a = shift 0 t := by
  induction ha with
  | sample => exact ⟨_, rfl⟩
  | bound _ _ ih ik =>
    obtain ⟨r,rfl⟩ := ih
    obtain ⟨s,rfl⟩ := ik
    cases i
    · rcases le_total r s with h | h
      · exact ⟨s, sup_eq_right.mpr (shift_mono_right _ h)⟩
      · exact ⟨r, sup_eq_left.mpr (shift_mono_right _ h)⟩
    · rcases le_total r s with h | h
      · exact ⟨r, inf_eq_left.mpr (shift_mono_right _ h)⟩
      · exact ⟨s, inf_eq_right.mpr (shift_mono_right _ h)⟩

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma raw {m} {w : K → S A} (hw : D.Phrase m w) : Jensen.Word S D.letters w := by
  induction hw with
  | letter h => exact .var h
  | mul _ _ ih ik => exact .mul ih ik

private lemma harmonic (hr : D.Ready U i) {l h} (hh : D.Tune l h) : HarmOn U h := by
  induction hh with
  | zero => exact harmOn_const _
  | tone h => exact hr.harm h
  | add _ _ ih ik => exact ih.add ik

private lemma offset_le (i : Side) (x : S A) {a b : ℝ} (h : a ≤ b) :
    i.LE (shift x (-(i.orient b))) (shift x (-(i.orient a))) := by
  cases i
  · exact shift_mono_right x (neg_le_neg h)
  · simpa using shift_mono_right x h

variable [IsAlgClosed K] [CompleteSpace K]

private lemma wpsh (hr : D.Ready U i) {k} {w : K → S A} (hw : D.Basic k w)
    {a} (ha : Anchor (pt ⁻¹' U) i w a) {p} (hp : p ∈ U) {h} (hh : HarmAt p h) :
    WPSHAt p (fun z => i.gap (shift (w z) (h z)) a) := by
  rcases hw with rfl | ⟨m,-,hw⟩
  · obtain ⟨t,rfl⟩ := test_zero ha
    cases i
    · simp only [Side.pos_gap]
      simp_rw [gap_shift_right _ _ t, shift_shift, gap_shift_self, S.mass, one_mul]
      exact (hh.add (harmAt_const _)).wpshAt.max (wpshAt_const _)

    · simp only [Side.neg_gap]
      simp_rw [gap_shift_right, shift_shift, gap_shift_self, S.mass, one_mul]
      exact ((harmAt_const _).add hh.neg).wpshAt.max (wpshAt_const _)
  · exact hr.test (raw hw) ha p hp hh

private lemma trial (hr : D.Ready U i)
    (k : ℕ) {b : Box K} (hb : b.set ⊆ interior U) {x : K} (hx : pt x ∈ b.set)
    {Z : Set K} (hzu : Z ⊆ pt ⁻¹' U) (hz : ∀ p ∈ b.bd, Z ∈ p.cn)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset K) (ht : t.Nonempty), (t : Set K) ⊆ Z ∧ ∀ n : ℕ, 0 < n →
      Low D i ⟨x, t, ht, n*δ⟩ (k*n) ((2^n)⁻¹) := by
  obtain ⟨H, hH, hl⟩ := hr.large k
  obtain ⟨B, hbB, hB⟩ := b.exists_larger (fun _ hp => isOpen_interior.mem_nhds (hb hp))
  have ho : ∀ p ∈ B.bd, ∀ z ∈ Z, ∀ᶠ y in p.cn, D.Near i k H z y :=
    fun p hp _ hz => ((tendsto_pt_cn p).eventually
      (mem_interior_iff_mem_nhds.mp (hB (B.bd_subset hp)))).mono
        fun y => hl _ (hzu hz) y
  obtain ⟨c, hcx, hc, f, hf, hfx, t, ht, htz, h⟩ :=
    barrier hbB hx hz hδ hH (fun z hz => hr.small k (by positivity) z (hzu hz)) ho
  refine ⟨t, ht, htz, fun n hn => ?_⟩
  let P : Trial K := ⟨x, t, ht, n*δ⟩
  have hu := hc.trans (hB.trans interior_subset)

  have hn' : (0 : ℝ) ≤ n := by positivity
  let r y := -(i.orient (n * f y))
  have hr' : HarmOn c.set r := by
    cases i
    · exact (hf.const_mul _).neg
    · exact (hf.const_mul _).neg.neg
  suffices aux : ∀ {l g}, l ≤ k*n → D.Tune l g → ∀ {A} {w : K → S A}, D.Basic (k*n) w →
      P.loss i (fun z => shift (w z) (g z)) ≤ (2^n)⁻¹ from
    ⟨fun hl hg => aux hl hg (.inl rfl),
     fun hl hg _ _ _ hm hw => aux hl hg (.inr ⟨_,hm,hw⟩)⟩
  intro l g hle hg A w hw
  let v z := shift (w z) (g z)
  let a := i.collect ht v
  have ha : Anchor (pt ⁻¹' U) i w a :=
    .collect ht fun z hz => .sample (hzu (htz hz)) _
  have wps : WPSHOn c.set (fun z => i.gap (shift (v z) (r z)) a) := by
    simp only [v, shift_shift]
    exact fun p hp => wpsh hr hw ha (hu hp) (((harmonic hr hg) p (hu hp)).add (hr' p hp))
  have bd : ∀ p ∈ c.bd, ∀ᶠ y in p.cn,
      i.gap (shift (v y) (r y)) a ≤ (2^n)⁻¹ := by
    intro p hp
    filter_upwards [h p hp] with y hy
    obtain ⟨z,hz,d,hd,he⟩ := hy
    refine (gap_mono i (offset_le i _ (mul_le_mul_of_nonneg_left hd hn'))).trans ?_
    exact (gap_anti i (i.le_collect ht v hz)).trans (he hn hle hg hw)

  exact (gap_mono i (offset_le i _ (mul_le_mul_of_nonneg_left hfx hn'))).trans
    (wps.boundPSH.compare c (Subset.refl _) _ (harmOn_const _) bd x hcx)

lemma Expands.center {k} {y : K → S A} (he : D.Expands i y k 2)
    (hc : S.Convolution) (hr : D.Ready U i)
    {b : Box K} (hb : b.set ⊆ interior U) {x : K} (hx : pt x ∈ b.set)
    (h : ∀ p ∈ b.bd, ∀ᶠ z in p.cn, value i (y z) ≤ 0) :
    value i (y x) ≤ 0 := by
  let Z := {z | pt z ∈ U ∧ value i (y z) ≤ 0}
  have hz p (hp : p ∈ b.bd) : Z ∈ p.cn :=
    ((tendsto_pt_cn p).eventually
      (mem_interior_iff_mem_nhds.mp (hb (b.bd_subset hp)))).and (h p hp)
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_
  obtain ⟨t, ht, hs, hl⟩ := trial hr k hb hx (Z := Z) (fun _ h => h.1) hz hδ
  exact he.gain (P := ⟨x, t, ht, δ⟩) hc (fun _ h => (hs h).2) fun n hn =>
    ⟨_, (mul_inv_cancel₀ (by positivity)).le, hl n hn⟩

end Deck
end OAI.NumberTheory.Langlands.Jensen.Power
