module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI

import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Feed
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Rear
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Dom

/-!
# True tap postprocessing, including rears

MT6. Tiny lookup-table implementation of the finite exact-control step.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

open EN Analysis.Langlands.Square Filter MeasureTheory Topology

variable (B : Bank) [B.OK]
  {A : AL} {p : Profile}

private lemma field_tap (hp : IsTap p) (A C : AL) (f : A → C) :
    Sees (B.shade C p) (B.shade A p).state f := by
  unfold Sees Emit
  rw [← shade_prod A C hp.reg]
  exact B.push_shade (A.prod C) (A.prod C) hp _

/-- Control at a true tap: arbitrary postprocessing of a finite-group reading. -/
public lemma post_tap (hp : IsTap p) {X : L} {x : State B.geo X} {f : X → A}
    (h : Sees (B.shade A p) x f) (C : AL) (e : A → C) :
    Sees (B.shade C p) x (e ∘ f) := by
  -- The y-pad and the table.
  let y := (B.shade A p).state
  let D := labOf (A → C)
  have u := h.feed ((field_tap B hp A D (fun a i => e (a-i))).snd x)
  -- Table-add is readable; read entry a before and after.
  have v := field_tap B hp (A.prod D) C (fun z => z.2 z.1)
  rw [shade_prod A D hp.reg] at v
  refine sees_fst (y := y) |>.mp (u.diff_feed (v.suffix x) ?_)
  intro a b
  change b a.2 + e (a.2 + f a.1 - a.2) - b a.2 = e (f a.1)
  simp

private lemma clip {s : Cut} (hs : Region s) {t} (ht : 0 ≤ t) :
    ∃ q : ℕ → Profile,
      (∀ n, IsTap (q n) ∧ ∃ b, 0 ≤ b ∧ q n ≤ᵐ[ω] patch sᶜ b) ∧
      Dom ω atTop (fun n => q n ⊓ fun _ => t) (patch sᶜ t) := by
  obtain ⟨p,hp,h₀,ha⟩ := hs.exterior
  let q (n : ℕ) := (n:ℝ) • p
  have hq n : IsTap (q n) := hp.smul (Nat.cast_nonneg _)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨c,hc⟩ := (hq n).bound
    refine ⟨hq n, max c 0, le_max_right _ _, ?_⟩
    filter_upwards [ha,ae_arc] with x he hx
    by_cases h : x ∈ s
    · simp [q,patch,h,he.mpr h]
    · simpa [patch,h] using ((le_abs_self _).trans (hc x hx)).trans (le_max_left _ 0)
  · exact fun n => (hq n).continuous.aemeasurable.min aemeasurable_const
  · refine ⟨_,memLp_const t,fun _ => .of_forall fun x => ?_⟩
    exact abs_le.mpr ⟨(neg_nonpos.mpr ht).trans (le_min (mul_nonneg (Nat.cast_nonneg _) (h₀ x)) ht),
      min_le_right _ _⟩
  · filter_upwards [ha] with x he
    refine tendsto_const_nhds.congr' ?_
    by_cases h : x ∈ s
    · simp [patch,h,q,he.mpr h,ht]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t / p x))]
        with n hn
      simp [patch,h,q]
      exact (div_le_iff₀ (lt_of_le_of_ne (h₀ x) (Ne.symm (mt he.mp h)))).mp hn

/-- Exhaust the exterior screen. -/
public lemma rear_type [FiniteAPI B.geo]
    {m : Model B} {s : Cut} (hs : Region s)
    {f : Ω → A} (h : m.Clear sᶜ f) :
    m.TypeOn s f := by
  intro t ht
  have hr := reg_patch hs.meas.compl t
  obtain ⟨q,hq,hd⟩ := clip hs ht
  have hclip n := (hq n).1.reg.inf (reg_const t)
  refine ⟨h.cyl,fun C e => ?_⟩
  have hv := B.tendsto_shade C hr hclip (hd.gap (hr.mono_exponent le_top))
  rw [tendsto_iff_dist_tendsto_zero] at hv
  simp_rw [Em.dist_state] at hv
  refine Model.Read.limit _ (tendsto_iff_dist_tendsto_zero.mpr hv) (.of_forall fun n => ?_)
  obtain ⟨hp,b,hb,hbq⟩ := hq n
  have hz : m.Read (B.shade A (q n)) f :=
    (h b hb).mono (B.shade_mono A hp.reg (reg_patch hs.meas.compl b) hbq)
  refine hz.yields (hz.cyl.map e) fun _ hk => (B.post_tap hp hk C e).mono ?_
  exact B.shade_mono C (hclip n) hp.reg (.of_forall fun _ => inf_le_left)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

