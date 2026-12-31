module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Reading scalar tests

Scalar convergence everywhere along sections (including varying with
microscopic index) gives convergence in an assay Reading and transfers
comparisons. For a countable directed collection, pointwise approximation
suffices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter MeasureTheory PressureRoots
open scoped Topology

variable {I Ω : Type} {X : I → Type} [MeasurableSpace Ω]
    (A : Assay X Ω) (U : UFrame I)

structure Test (x : I → Ω → ℝ) (v : (I → Ω) → ℝ) : Prop where
  integrable : ∀ᶠ i in U.f, Integrable (x i) A.prob
  point (e : I → Ω) : Tendsto (fun i => x i (e i)) U.f (𝓝 (v e))

def reading (R : I → Reading Ω) (x : I → Ω → ℝ) : ℝ :=
  limUnder U.f (fun i => A.read (R i) (x i))

variable {A U} [IsProbabilityMeasure A.prob]

private lemma read_const (r : Reading Ω) (c : ℝ) : A.read r (fun _ => c) = c := by
  cases r
  · rfl
  simp [Assay.read]

lemma reading_const (R : I → Reading Ω) (c : ℝ) :
    reading A U R (fun _ _ => c) = c := by
  simp only [reading,read_const]
  exact tendsto_const_nhds.limUnder_eq

private lemma read_high (r : Reading Ω) {x : Ω → ℝ} (hx : Integrable x A.prob)
    {c : ℝ} (h : ∀ e, x e ≤ c) : A.read r x ≤ c := by
  rw [← read_const (A := A) r c]
  cases r
  · exact h _
  exact integral_mono hx (integrable_const _) h

private lemma read_low (r : Reading Ω) {x : Ω → ℝ} (hx : Integrable x A.prob)
    {c : ℝ} (h : ∀ e, c ≤ x e) : c ≤ A.read r x := by
  rw [← read_const (A := A) r c]
  cases r
  · exact h _
  exact integral_mono (integrable_const _) hx h

namespace Test

variable {x y : I → Ω → ℝ} {v w : (I → Ω) → ℝ}

omit [IsProbabilityMeasure A.prob] in
lemma sub (h : Test A U x v) (k : Test A U y w) :
    Test A U (x-y) (v-w) :=
  ⟨(h.integrable.and k.integrable).mono (fun _ p => p.1.sub p.2),
    fun e => (h.point e).sub (k.point e)⟩

lemma const (c : ℝ) : Test A U (fun _ _ => c) (fun _ => c) :=
  ⟨.of_forall fun _ => integrable_const _,fun _ => tendsto_const_nhds⟩

variable [U.CI] (R : I → Reading Ω)

lemma read_tendsto (h : Test A U x v) :
    Tendsto (fun i => A.read (R i) (x i)) U.f (𝓝 (reading A U R x)) := by
  have := nonempty_of_isProbabilityMeasure A.prob
  obtain ⟨c,hc⟩ : ∃ c, ∀ᶠ i in U.f, ∀ e, |x i e| ≤ c := by
    by_contra! h'
    obtain ⟨e,he⟩ := U.saturation_nat (P := fun i k e => (k:ℝ) ≤ |x i e|) (by
      intro n
      filter_upwards [h' n] with i hi
      obtain ⟨e,he⟩ := hi
      exact ⟨e,fun k hk => le_trans (by exact_mod_cast hk.le) he.le⟩)
    obtain ⟨k,hk⟩ := exists_nat_gt |v e|
    exact hk.not_ge (ge_of_tendsto (h.point e).abs (he k))
  have b : ∀ᶠ i in U.f, A.read (R i) (x i) ∈ Set.Icc (-c) c := by
    filter_upwards [hc,h.integrable] with i hi g
    exact ⟨read_low _ g (fun e => (abs_le.mp (hi e)).1),
      read_high _ g (fun e => (abs_le.mp (hi e)).2)⟩
  obtain ⟨t,-,ht⟩ := (isCompact_Icc (a := -c) (b := c)).ultrafilter_le_nhds'
    (U.ultra.map (fun i => A.read (R i) (x i))) b
  change Tendsto (fun i => A.read (R i) (x i)) U.f (𝓝 t) at ht
  rw [reading, ht.limUnder_eq]
  exact ht

lemma reading_sub (h : Test A U x v) (k : Test A U y w) :
    reading A U R (x-y) = reading A U R x - reading A U R y := by
  refine tendsto_nhds_unique ((h.sub k).read_tendsto R)
    (((h.read_tendsto R).sub (k.read_tendsto R)).congr' ?_)
  filter_upwards [h.integrable, k.integrable] with i p q
  dsimp
  cases R i
  · rfl
  exact (integral_sub p q).symm

lemma upper (h : Test A U x v) {c : ℝ} (hc : ∀ e, v e ≤ c) : reading A U R x ≤ c := by
  have := nonempty_of_isProbabilityMeasure A.prob
  refine le_of_forall_gt_imp_ge_of_dense (fun b hb => le_of_tendsto (h.read_tendsto R) ?_)
  have pt : ∀ᶠ i in U.f, ∀ e, x i e ≤ b :=
    U.eventually_forall.mpr (fun e => (h.point e).eventually (ge_mem_nhds ((hc e).trans_lt hb)))
  filter_upwards [h.integrable, pt] with i hi p
  exact read_high _ hi p

lemma mono (h : Test A U x v) (k : Test A U y w) (hle : v ≤ w) :
    reading A U R x ≤ reading A U R y := by
  rw [← sub_nonpos, ← h.reading_sub R k]
  exact (h.sub k).upper R (fun e => sub_nonpos.mpr (hle e))

lemma lower (h : Test A U x v) {c : ℝ} (hc : ∀ e, c ≤ v e) : c ≤ reading A U R x := by
  simpa only [reading_const] using mono R (const c) h hc

lemma via_countable (h : Test A U x v)
    {K : Type*} [Countable K] [Nonempty K]
    {y : K → I → Ω → ℝ} {w : K → (I → Ω) → ℝ}
    (test : ∀ k, Test A U (y k) (w k))
    (dir : Directed (· ≤ ·) w)
    (pt : ∀ e, ∀ δ > 0, ∃ k, v e ≤ w k e + δ)
    {b : ℝ} (hy : ∀ k, reading A U R (y k) ≤ b) :
    reading A U R x ≤ b := by
  have := nonempty_of_isProbabilityMeasure A.prob
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  obtain ⟨k,hk⟩ : ∃ k, ∀ e, v e - w k e ≤ ε := by
    by_contra! h'
    obtain ⟨e,he'⟩ := U.saturation (P := fun i k e => ε ≤ x i e - y k i e) (by
      intro s
      obtain ⟨k,hk⟩ := dir.finset_le s
      obtain ⟨e,gt⟩ := h' k
      have p : ∀ᶠ i in U.f, ∀ j ∈ s, ε ≤ x i (e i) - y j i (e i) :=
        (eventually_all_finset _).mpr fun j hj =>
          ((h.point e).sub ((test j).point e)).eventually
            (le_mem_nhds (gt.trans_le (sub_le_sub_left (hk j hj e) _)))
      exact p.mono (fun i hp => ⟨e i,hp⟩))
    obtain ⟨k,hk⟩ := pt e (ε/2) (half_pos he)
    linarith [ge_of_tendsto ((h.point e).sub ((test k).point e)) (he' k)]
  have s := (h.sub (test k)).upper R hk
  rw [h.reading_sub R (test k)] at s
  linarith [hy k]

end Test
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
