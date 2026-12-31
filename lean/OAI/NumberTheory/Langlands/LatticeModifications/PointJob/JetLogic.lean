module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Jet
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Jet uniqueness

When the displacement attains its expected prefix profile, a deep sensor reading
of optimal rank is forced in rank, including in generic position (not just through
an initially prescribed window). No uniform bound on delays is assumed. Also
the quantitative estimate on the error from excess rank.
-/

open OAI.CategoryTheory.Langlands

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

namespace PointJob

open Combinatorics.Langlands

section

variable [GenericSeed.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : FB C}

-- Normalized length and gap comparison on reduction.
theorem weight (K : Sb (gen _ V)) {t : ℝ} (ht : 0 ≤ t) :
    rk (genRed t K) = t * rk K := by
  obtain ⟨X, _, f, _, hf, rfl⟩ := gen_lift_cut K
  rw [genRed_range hf.mono]
  change (len C).rk ((win t).map f) = t * (len _).rk ((gen C).map f)
  rw [Length.rk_monic _ (hf.mono t), Length.rk_monic _ hf.mono.gen,
    len_gen, Length.win_eq _ _ t, max_eq_left ht]

theorem scaledGap (K L : Sb (gen _ V)) {t : ℝ} (ht : 0 ≤ t) :
    gap (genRed t K) (genRed t L) ≤ t * gap K L := by
  rw [gap, gap, mul_sub, ← weight _ ht, ← weight _ ht]
  exact sub_le_sub_left (rk_mono (le_inf (genRed_mono _ inf_le_left)
    (genRed_mono _ inf_le_right))) _

omit [GenericSeed] in
private theorem gap_seq {A : Ac} [Abel A] [Measured A] {X Y Z : A}
    (f : Mor X Y) (g : Mor Y Z) : gap f.range g.ker = (len A).rk (f ≫ₐ g) := by
  have h := (len A).sb_push_add g f.range
  rw [← Mor.range_seq] at h
  exact sub_eq_iff_eq_add.mpr h.symm

/-- Generic gap detected by arbitrarily long windows. -/
theorem gap_limit (K L : Sb (gen _ V)) :
    Tendsto (fun d => gap (genRed d K) (genRed d L) / d) atTop (𝓝 (gap K L)) := by
  obtain ⟨_, _, f, _, hf, rfl⟩ := gen_lift_cut K
  obtain ⟨_, _, _, g, hg, rfl⟩ := gen_lift_cut L
  rw [hg.gen.exact.range, gap_seq]
  simpa only [genRed_range hf.mono, genRed_ker hg.epi, gap_seq, AF.map_seq] using
    tendsto_gen_rank (f ≫ₐ g)

/-- Clipping a prefix doesn't decrease the merit of a proposed approximant. -/
theorem clip_test {d t : ℝ} (ht : t ≤ d) (X : Sb (win d V)) :
    rk ((up V ht).pull X) = rk (X ⊓ (tau t _).ker) ∧
    ∀ K : Sb (gen _ V), gap ((up V ht).pull X) (genRed t K) ≤ gap X (genRed d K) := by
  constructor
  · rw [Sb.rk_eq, ← (len C).sb_push_monic (monic_up V ht), Mor.push_pull,
      (exact_up_tau V ht).range]; rfl
  · intro K
    rw [← genRed_up K ht]
    exact Mor.gap_pull ..

end

variable {I : Type*} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}
  {P : PointJob C V} {U : UFrame I} {v : ℝ} {K L : ∀ i, Sb (gen _ (V i))}

theorem JetCert.deep (k : P.JetCert U v K) : P.Deep U v K := by
  intro B hB ε hε
  filter_upwards [k.captures 1 one_pos B hB ε hε] with i hi
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  simpa only [zero_mul, zero_add] using hi D hD

theorem JetCert.small (k : P.JetCert U v K) (h : P.Positive U) : P.Small U v K 0 := by
  intro ε hε
  filter_upwards [h, k.rank.eventually (gt_mem_nhds (lt_add_of_pos_right (P.r v) hε))]
    with i hi he
  rw [add_zero, ← div_le_iff₀ hi.2]
  exact le_of_lt he

theorem Strong.deep (k : P.Strong U v K) : P.Deep U v K := by
  intro B hB ε hε
  filter_upwards [k (ε/B) (by positivity)] with i hi
  filter_upwards [hi, eventually_ge_atTop (0:ℝ)] with D hk hD S hS
  calc
    _ ≤ ∑ s ∈ S, ε / B * P.mass i * D :=
      (gap_sup_left ..).trans (Finset.sum_le_sum fun s hs => hk _ (hS.1 hs))
    _ = (S.card * P.mass i) * (ε/B*D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ B * P.unit i * (ε/B*D) := mul_le_mul_of_nonneg_right hS.2 (by positivity)
    _ = _ := by field_simp

omit [GenericSeed] in
private theorem gap_left {A : Type*} [Lattice A] [Ranked A] (x y z : A) :
    gap y z - rk y ≤ gap x y + gap x z - rk x := by
  have : gap y x = gap x y + rk y - rk x := by rw [gap, gap, inf_comm]; ring
  linarith only [this, gap_triangle y x z]

/-- The lower bound and stability in one inequality. -/
theorem Deep.margin (k : P.Deep U v K) (l : P.Deep U v L) (h : P.Full U v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, gap (K i) (L i) ≤ rk (K i) - (P.r v - ε) * P.unit i := by
  obtain ⟨b, hb, hbv, B, hB, he⟩ := h (ε/3) (by positivity)
  have ha : 0 < ε / 3 * b := by positivity
  filter_upwards [he, k B hB _ ha, l B hB _ ha] with i hi hk hl
  apply le_of_tendsto ((gap_limit (K i) (L i)).comp (tendsto_id.const_mul_atTop hb))
  filter_upwards [hi, hk, hl, eventually_gt_atTop (0:ℝ)] with D hi' hk' hl' hD
  obtain ⟨S,hS,hfull⟩ := hi'
  change gap (genRed (b*D) (K i)) (genRed _ (L i)) / (b*D) ≤ _
  apply (div_le_iff₀ (by positivity)).mpr
  have c := clip_test (mul_le_mul_of_nonneg_right hbv hD.le) (bid (v*D) S)
  rw [← c.1] at hfull
  have a := (gap_left ..).trans <|
    sub_le_sub (add_le_add ((c.2 _).trans (hk' S hS)) ((c.2 _).trans (hl' S hS))) hfull
  rw [weight (K i) (mul_pos hb hD).le] at a
  linarith only [a]

theorem Deep.near {η : ℝ} (k : P.Deep U v K) (l : P.Deep U v L) (h : P.Full U v)
    (s : P.Small U v K η) : P.Near U K L η := by
  intro ε hε
  filter_upwards [k.margin l h (ε/2) (by positivity), s (ε/2) (by positivity)] with i g a
  linarith only [g, a]

theorem Deep.rank (k : P.Deep U v K) (h : P.Full U v)
    (s : P.Small U v K 0) (p : P.Positive U) :
    Tendsto (fun i => rk (K i) / P.unit i) U.f (𝓝 (P.r v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [p, k.margin k h (ε/2) (by positivity), s (ε/2) (by positivity)] with i hp lo hi
  rw [gap_self, sub_nonneg, ← le_div_iff₀ hp.2] at lo
  rw [← div_le_iff₀ hp.2] at hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [lo, hi, hε]

theorem Strong.smaller {w : ℝ} (k : P.Strong U w K) (h : v ≤ w) :
    P.Strong U v K := by
  intro ε hε
  filter_upwards [k ε hε] with i hi
  filter_upwards [hi, eventually_ge_atTop (0:ℝ)] with D hw hD s hs
  have he := mul_le_mul_of_nonneg_right h hD
  rw [← genRed_down _ he, ← genRed_down (K i) he]
  exact (Mor.gap_push ..).trans (hw _ hs)

theorem bid_down {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] {V : FB C}
    {d e : ℝ} (h : d ≤ e) (S : Finset (Sb (gen _ V))) :
    (down V h).push (bid e S) = bid d S := by
  apply le_antisymm
  · refine Mor.push_le_iff.mpr (Finset.sup_le fun a ha => Mor.push_le_iff.mp ?_)
    rw [genRed_down]; exact Finset.le_sup ha
  refine Finset.sup_le fun a ha => ?_
  rw [← genRed_down _ h]
  exact Mor.push_mono _ (Finset.le_sup ha)

theorem Deep.smaller {w : ℝ} (k : P.Deep U w K) (h : v ≤ w) :
    P.Deep U v K := by
  intro B hB ε hε
  filter_upwards [k B hB ε hε] with i hi
  filter_upwards [hi, eventually_ge_atTop (0:ℝ)] with D hw hD S hS
  have he := mul_le_mul_of_nonneg_right h hD
  rw [← bid_down he, ← genRed_down _ he]
  exact (Mor.gap_push ..).trans (hw _ hS)

/-- Nesting, including uniqueness when both rank limits are prescribed at v=w. -/
theorem JetCert.near {w : ℝ} (k : P.JetCert U v K) (l : P.JetCert U w L)
    (h : v ≤ w) (p : P.Positive U) (f : P.Full U v) :
    P.Near U K L 0 :=
  k.deep.near (l.deep.smaller h) f (k.small p)

/-- Transfer *all* windows from a nearby generic cut, without knowing delays. -/
theorem Captures.transfer {η θ : ℝ} (k : P.Captures U v K η) (l : P.Near U K L θ)
    (hv : 0 < v) : P.Captures U v L (η + θ) := by
  intro b hb B hB ε hε
  filter_upwards [k b hb B hB (ε/2) (by positivity), l (ε/2/v) (by positivity)]
    with i hk hl D hD S hS
  apply (gap_triangle ..).trans
  have hw : 0 ≤ v*D := mul_nonneg hv.le (hb.le.trans hD)
  refine (add_le_add (hk D hD S hS)
    ((scaledGap _ _ hw).trans (mul_le_mul_of_nonneg_left hl hw))).trans_eq ?_
  field_simp
  ring

theorem JetCert.recover (k : P.JetCert U v K) (l : P.Deep U v L) (s : P.Small U v L 0)
    (hv : 0 < v) (p : P.Positive U) (h : P.Full U v) : P.JetCert U v L where
  rank := l.rank h s p
  captures := by simpa only [add_zero] using k.captures.transfer (k.deep.near l h (k.small p)) hv

end PointJob
end OAI.NumberTheory.Langlands.LatticeModifications
end
end

/-!
# Narrowing

Use standalone local assays for exact coverage at smaller windows; then
validating or lifting a claim requires only the stronger deep representative.
Such deep approximants and validity diagonalize via a single condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

namespace PointJob

variable {I : Type*} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}

/-- Arbitrarily good local trims. Deep (and not necessarily Strong). -/
def LocalWitness (P : PointJob C V) (U : UFrame I) (v : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∃ K, P.Deep U v K ∧ P.Small U v K η ∧ P.Captures U v K η

/-- Finite-accuracy deep condition on one raw index. -/
def Narrow (P : PointJob C V) (v ε : ℝ) (i : I) (K : Sb (gen _ (V i))) : Prop :=
  rk K ≤ (P.r v + ε) * P.unit i ∧
    ∀ᶠ D in atTop, ∀ r ∈ P.box i D, gap (genRed (v*D) r) (genRed _ K) ≤ ε * P.mass i * D

variable {P : PointJob C V} {U : UFrame I} {v : ℝ} {K : ∀ i, Sb (gen _ (V i))}

theorem LocalWitness.jet (w : P.LocalWitness U v) (p : P.Positive U)
    (h : P.Full U v) (a : 0 < v) (k : P.Deep U v K) (s : P.Small U v K 0) :
    P.JetCert U v K where
  rank := k.rank h s p
  captures := by
    intro b hb B hB ε hε
    let η := ε/4/v
    obtain ⟨_, d, m, c⟩ := w η (by unfold η; positivity)
    have e : 0 * v + ε = (η+η)*v+ε/2 := by unfold η; field_simp; ring
    rw [e]
    exact c.transfer (d.near k h m) a b hb B hB _ (by positivity)

theorem Strong.narrow {η ε} (k : P.Strong U v K) (s : P.Small U v K η)
    (he : 0 < ε) (h : η < ε) :
    ∀ᶠ i in U.f, P.Narrow v ε i (K i) := by
  filter_upwards [s (ε-η) (by linarith), k ε he] with i a b
  exact ⟨by linarith, b⟩

theorem of_narrow {ε : I → ℝ} (p : P.Positive U)
    (t : Tendsto ε U.f (𝓝 0)) (h : ∀ᶠ i in U.f, P.Narrow v (ε i) i (K i)) :
    P.Strong U v K ∧ P.Small U v K 0 := by
  constructor
  · intro δ hδ
    filter_upwards [p, h, t.eventually (gt_mem_nhds hδ)] with i pi hi ei
    filter_upwards [hi.2, eventually_ge_atTop (0:ℝ)] with D hd hp r hr
    exact (hd _ hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_lt ei) pi.1.le) hp)
  · intro δ hδ
    filter_upwards [p, h, t.eventually (gt_mem_nhds hδ)] with i pi hi ei
    rw [add_zero]
    exact hi.1.trans (mul_le_mul_of_nonneg_right (by gcongr) pi.2.le)

theorem select [U.CI] (p : P.Positive U)
    (good : ∀ i, Sb (gen _ (V i)) → Prop)
    (h : ∀ ε > (0:ℝ), ∃ L, P.Strong U v L ∧ P.Small U v L ε ∧ ∀ᶠ i in U.f, good i (L i)) :
    ∃ K, P.Strong U v K ∧ P.Small U v K 0 ∧ ∀ᶠ i in U.f, good i (K i) := by
  let ε := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have H n : 0 < ε n := by unfold ε; positivity
  choose L d s g using fun n => h (ε n/2) (half_pos (H n))
  obtain ⟨f,tf,hf⟩ := U.diagonal fun n =>
    ((d n).narrow (s n) (H n) (half_lt_self (H n))).and (g n)
  refine ⟨fun i => L (f i) i, ?_⟩
  rw [← and_assoc]
  refine ⟨of_narrow p (tendsto_one_div_add_atTop_nhds_zero_nat.comp tf) ?_, ?_⟩
  · exact hf.mono fun _ hi => (hi _ le_rfl).1
  · exact hf.mono fun _ hi => (hi _ le_rfl).2
