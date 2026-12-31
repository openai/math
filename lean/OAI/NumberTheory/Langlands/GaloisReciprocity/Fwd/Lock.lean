module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Maximum
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Shooting for a clear cut with a supermodular gain

Abstract ingredient to extract a clear horizontal cut. On a closed
sublattice with an isometric shift action, given a gain and a threshold, one
invariant cut attains the threshold and captures every cut whose translates
are confident (near the maximum gain-to-rank ratio). Use Cesàro averaging
and the greatest maximizer principle.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
open Delta

variable {L : Type*} [CompleteLattice L] [Ranked L] [MetricSpace L]

/-- One shift on a closed sublattice of cuts. -/
structure Lock (S : Set L) (shift : L → L) : Prop where
  bottom : ⊥ ∈ S
  inf : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S
  closed : IsClosed S
  shifts : MapsTo shift S S
  shift_rk : ∀ x ∈ S, rk (shift x) = rk x
  shift_inf : ∀ x ∈ S, ∀ y ∈ S, shift (x ⊓ y) = shift x ⊓ shift y
  shift_sup : ∀ x ∈ S, ∀ y ∈ S, shift (x ⊔ y) = shift x ⊔ shift y

namespace Lock

private abbrev U := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

private def avg (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f i) / n

private lemma avg_const (x : ℝ) {n : ℕ} (hn : 0 < n) :
    avg (fun _ => x) n = x := by
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp [avg, hp]

private lemma avg_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (n : ℕ) :
    avg f n ≤ avg g n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (Nat.cast_nonneg _)

private def Mean (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (avg f) U (𝓝 x)

private lemma large : ∀ᶠ n in U, 0 < n :=
  (Ultrafilter.of_le _ <| eventually_gt_atTop _)

private lemma Mean.exists {f : ℕ → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Icc a b) :
    ∃ x, Mean f x := by
  suffices hv : ∀ᶠ n in U, avg f n ∈ Icc a b by
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((Ultrafilter.of atTop).map (avg f))
      (le_principal_iff.mpr (show Icc a b ∈ U.map (avg f) from hv))
    exact ⟨_, hx⟩
  filter_upwards [large] with n hn
  exact ⟨(avg_const a hn).ge.trans (avg_mono (fun i => (h i).1) n),
    (avg_mono (g := fun _ => b) (fun i => (h i).2) n).trans (avg_const b hn).le⟩

private lemma Mean.const (x) : Mean (fun _ => x) x :=
  tendsto_const_nhds.congr' (large.mono fun _ hn => (avg_const x hn).symm)

private lemma Mean.mono {f g : ℕ → ℝ} {x y} (hf : Mean f x) (hg : Mean g y)
    (h : ∀ i, f i ≤ g i) : x ≤ y :=
  le_of_tendsto_of_tendsto' hf hg (avg_mono h)

private lemma Mean.add {f g : ℕ → ℝ} {x y} (hf : Mean f x) (hg : Mean g y) :
    Mean (fun i => f i + g i) (x+y) := by
  refine (Tendsto.add hf hg).congr fun n => ?_
  simp only [avg, Finset.sum_add_distrib, add_div]

private lemma Mean.le_shift {f : ℕ → ℝ} {x y} (hf : Mean f x)
    (hg : Mean (fun i => f (i+1)) y) (h : ∀ i, 0 ≤ f i) : x ≤ y := by
  have hz : Tendsto (fun n : ℕ => f 0 / n) U (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  refine (le_of_tendsto_of_tendsto' hf (Tendsto.add hg hz) (fun n => ?_)).trans (add_zero y).le
  dsimp [avg]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e := Finset.sum_range_sub f n
  rw [Finset.sum_sub_distrib] at e
  linear_combination h n - e


variable {S : Set L} {s : L → L}

private lemma iter (hs : Lock S s) (i : ℕ) : Lock S s^[i] := by
  induction i with
  | zero =>
    exact ⟨hs.bottom, hs.inf, hs.sup, hs.closed, mapsTo_id _, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ i ih =>
    refine ⟨hs.bottom, hs.inf, hs.sup, hs.closed, ih.shifts.comp hs.shifts,
      fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [Function.iterate_succ_apply, ih.shift_rk _ (hs.shifts hx), hs.shift_rk x hx]
    · rw [Function.iterate_succ_apply, hs.shift_inf x hx y hy, ih.shift_inf _ (hs.shifts hx)
        _ (hs.shifts hy), Function.iterate_succ_apply, Function.iterate_succ_apply]
    · rw [Function.iterate_succ_apply, hs.shift_sup x hx y hy, ih.shift_sup _ (hs.shifts hx)
        _ (hs.shifts hy), Function.iterate_succ_apply, Function.iterate_succ_apply]

/-- Given gain cap `e`, threshold `t` (typically a bit smaller).
Some invariant cut `c` achieves the threshold,
and captures each cut `x` whose translates have gain within `ε` of the cap. -/
theorem capture [RankMetric L] [CutOK L] (hs : Lock S s)
    {f : L → ℝ} (hf : Gain f) {e : ℝ} (cap : ∀ x, f x ≤ e * rk x) (t : ℝ) :
    ∃ c ∈ S, s c = c ∧ t * rk c ≤ f c ∧
      ∀ x ∈ S, ∀ ε, (∀ i : ℕ, e * rk x - ε ≤ f (s^[i] x)) →
        (e - t) * gap x c ≤ ε := by
  have nn (x) : 0 ≤ f x := hf.bot ▸ hf.mono bot_le
  have hm x : ∃ y, Mean (fun i => f (s^[i] x)) y :=
    Mean.exists fun _ => ⟨nn _, hf.mono (b := ⊤) le_top⟩
  choose g hg using hm
  have nn' x := (Mean.const 0).mono (hg x) fun _ => nn _
  have cont : ContinuousOn g S := by
    obtain ⟨K, hK, lip⟩ := hf.lip
    have aux {x y} (hx : x ∈ S) (hy : y ∈ S) : g x - g y ≤ K * rdist x y := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_le_rdist ..) hK)
      refine sub_le_iff_le_add'.mpr ((hg x).mono ((hg y).add (Mean.const _)) (fun i => ?_))
      have h := hs.iter i
      have he : gap (s^[i] x) (s^[i] y) = gap x y := by
        rw [gap, h.shift_rk x hx, ← h.shift_inf x hx y hy, h.shift_rk _ (hs.inf hx hy), gap]
      simpa only [he] using lip (s^[i] x) (s^[i] y)
    refine LipschitzOnWith.continuousOn (K := ⟨K,hK⟩) (LipschitzOnWith.of_dist_le_mul ?_)
    intro x hx y hy
    rw [Real.dist_eq, dist_eq_rdist, abs_sub_le_iff]
    exact ⟨aux hx hy, rdist_comm y x ▸ aux hy hx⟩
  have supm (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      g x + g y ≤ g (x ⊔ y) + g (x ⊓ y) := by
    refine ((hg x).add (hg y)).mono ((hg _).add (hg _)) (fun i => ?_)
    rw [(hs.iter i).shift_inf x hx y hy, (hs.iter i).shift_sup x hx y hy]
    exact hf.supermod ..
  let j := net g t
  have jc : ContinuousOn j S := cont.sub (continuousOn_const.mul continuous_rk.continuousOn)
  obtain ⟨c, hc, hj, great⟩ := exists_maximum (g := j) ⟨_, hs.bottom⟩
    (fun _ => hs.closed.isClosed_le continuousOn_const jc)
    (fun _ hx _ hy => hs.sup hx hy)
    (fun _ hx _ hy => hs.inf hx hy)
    (fun x hx y hy => by
      dsimp [j, net]
      linear_combination supm x hx y hy + t * rk_sup_add_rk_inf x y)
  have fixed : s c = c := by
    apply eq_of_le_of_not_lt
    · apply great _ (hs.shifts hc)
      dsimp [j, net]
      rw [hs.shift_rk c hc]
      exact sub_le_sub ((hg c).le_shift (hg (s c)) (fun _ => nn _)) le_rfl
    · exact fun h => (rk_strictMono h).ne (hs.shift_rk c hc)
  refine ⟨c,hc,fixed,?_,?_⟩
  · have hv : g c ≤ f c :=
      (hg c).mono (Mean.const _) fun i => le_of_eq (congrArg f (Function.iterate_fixed fixed i))
    have h := hj _ hs.bottom
    dsimp [j, net] at h
    rw [rk_bot] at h
    linear_combination h + nn' ⊥ + hv
  · intro x hx ε he
    have low := (Mean.const _).mono (hg x) he
    have high : g (x ⊓ c) ≤ e * rk (x ⊓ c) :=
      (hg _).mono (Mean.const _) fun i =>
        ((hs.iter i).shift_rk _ (hs.inf hx hc)) ▸ cap _
    have h := hj _ (hs.sup hx hc)
    dsimp [j, net] at h
    unfold gap
    linear_combination low + supm x hx c hc + high + h + t * rk_sup_add_rk_inf x c

end Lock
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
