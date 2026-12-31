module

public import OAI.NumberTheory.Langlands.Search.Upper.Listener
public import OAI.NumberTheory.Langlands.Search.Output
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreLimitBounded
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Payoffs of limit signals

Right sums converge to call differences, by secant inequalities. Thus
the two-test lower estimate gives the limit payoff inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper.Listener

open Probability.Langlands
open Filter Topology Finset

private theorem quadrature (q c : ℝ → ℝ) (range : ∀ t, q t ∈ Set.Icc 0 1)
    (sec : ∀ l u, l ≤ u →
      (u-l)*q u ≤ c l - c u ∧ c l - c u ≤ (u-l)*q l)
    {l u} (h : l ≤ u) {k : ℕ} (hk : 0 < k) :
    rightSum q l u k ≤ c l - c u ∧
      c l - c u ≤ rightSum q l u k + (u-l)/k := by
  let x (j : ℕ) := l + (u-l)*j/k
  have k0 : (k:ℝ) ≠ 0 := by positivity
  have nn : 0 ≤ (u-l)/k := by positivity
  have step (j) : x (j+1) - x j = (u-l)/k := by simp [x]; ring
  have ends : x 0 = l ∧ x k = u := by simp [x,k0]
  have one (j) := sec (x j) (x (j+1)) (sub_nonneg.mp (by rw [step]; exact nn))
  simp only [step] at one
  have tel (f : ℝ → ℝ) :
      ∑ j ∈ Finset.range k, (f (x j)-f (x (j+1))) = f l - f u := by
    rw [sum_range_sub' (fun j => f (x j)), ends.1,ends.2]
  have eq : rightSum q l u k = ∑ j ∈ Finset.range k, (u-l)/k*q (x (j+1)) := by
    rw [rightSum,mul_sum,← Fin.sum_univ_eq_sum_range]
    simp [x]
  rw [eq,← tel c]
  refine ⟨sum_le_sum (fun j _ => (one j).1), ?_⟩
  refine (sum_le_sum (fun j _ => (one j).2)).trans ?_
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← mul_sum,tel]
  exact mul_le_of_le_one_right nn (by linarith [(range l).2, (range u).1])

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}
  {z : ℝ} (R : Listener d H b x z) {f g : ∀ i, Score (L i)}

def rate (f a) := callPayoff (R.hears f).law a / den R.M

theorem rate_nn (f a) : 0 ≤ R.rate f a := div_nonneg (callPayoff_nonneg ..) R.pos.le

private theorem approx (hf : d.U.SBounded f) {l u} (h : l ≤ u) {k : ℕ} (hk : 0 < k) :
    rightSum (D d H x f z) l u k ≤ R.rate f l - R.rate f u ∧
      R.rate f l - R.rate f u ≤ rightSum (D d H x f z) l u k + (u-l)/k := by
  refine quadrature _ _ (R.c.D_range _ _) ?_ h hk
  intro a b hab
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  have sec := callSecants_callPayoff (R.bounded hf).l2.l1
  rw [rate,rate,← sub_div,le_div_iff₀ R.pos, div_le_iff₀ R.pos]
  have mul (t) : (b-a)*D d H x f z t * den R.M = (b-a)*rk (R.level f t) := by
    rw [R.rk_level]; ring
  rw [mul,mul]
  constructor
  · have hi := sec.upper_closed hlt
    rw [Score.law_real_Ici] at hi
    exact (mul_le_mul_of_nonneg_left (rk_mono ((R.has hf).upper b))
      (sub_nonneg.mpr hab)).trans (by linarith)
  · have lo := (sec hlt).1
    rw [Score.law_real_Ioi] at lo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rk_mono ((R.has hf).lower a))
      (sub_nonneg.mpr hab))
    linarith

theorem tendsto_sum (hf : d.U.SBounded f) {l u} (h : l ≤ u) :
    Tendsto (rightSum (D d H x f z) l u) atTop (𝓝 (R.rate f l - R.rate f u)) := by
  let r := R.rate f l - R.rate f u
  have low : Tendsto (fun k : ℕ => r - (u-l)/k) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub
      (tendsto_const_nhds.div_atTop (a := u-l) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun _ hk => sub_le_iff_le_add.mpr (R.approx hf h hk).2
  · exact (eventually_gt_atTop 0).mono fun _ hk => (R.approx hf h hk).1

theorem sum_le (hf : d.U.SBounded f) {l u} (h : l ≤ u) {k : ℕ} (hk : 0 < k) :
    rightSum (D d H x f z) l u k ≤ R.rate f l :=
  (R.approx hf h hk).1.trans (sub_le_self _ (R.rate_nn ..))

theorem rate_high {l u} (hf : ∀ᶠ i in d.U.f, (f i).InRange l u) :
    R.rate f u = 0 := by
  rw [rate,Score.callPayoff_high (R.range hf).l2.l1 (R.range hf).2, zero_div]

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  {s : I → ℝ} (O : RankLimit d.U L s A)

private theorem tendsto_mean (pos : 0 < den A) (hf : d.U.SBounded f) :
    Tendsto (fun w : d.Ω => (f w.2).mean / den (L w.2)) d.W.f
      (𝓝 ((O.score f).mean / den A)) := by
  suffices h : Tendsto (fun i => (f i).mean / den (L i)) d.U.f
      (𝓝 ((O.score f).mean / den A)) from h.comp d.snd.tendsto
  have den : Tendsto (fun i => s i * den (L i)) d.U.f (𝓝 (den A)) := by
    have h := O.tendsto_rk ⊤
    rw [TopHomClass.map_top] at h
    exact h
  refine (((O.hasScore hf).mean_bounded hf).div den pos.ne').congr' ?_
  filter_upwards [den.eventually (lt_mem_nhds pos)] with i hi
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hi.ne')

theorem tests (pos : 0 < den A) (hf : d.U.SBounded f) (hg : d.U.SBounded g) (a) :
    (R.hears f ⊓ Score.constant a).mean / den R.M + R.rate g a ≤
      (O.score (f ⊔ g)).mean / den A := by
  obtain ⟨i,j,fh,gh⟩ := hf.common hg
  let l := min i (a-1)
  let u := max j a
  have ha : l < a := (min_le_right ..).trans_lt (by linarith)
  have hu : a ≤ u := le_max_right ..
  have fr : ∀ᶠ i in d.U.f, (f i).InRange l u :=
    fh.mono fun _ h => h.mono (min_le_left ..) (le_max_left ..)
  have gr : ∀ᶠ i in d.U.f, (g i).InRange l u :=
    gh.mono fun _ h => h.mono (min_le_left ..) (le_max_left ..)
  have first : (R.hears f ⊓ Score.constant a).mean / den R.M =
      l + (R.rate f l - R.rate f a) := by
    have h := (R.range fr).l2.l1
    rw [rate,rate,Score.callPayoff_low h (R.range fr).1]
    have eq := Score.callPayoff_add_inf h a
    change _ = l + (((R.hears f).mean - den R.M*l)/den R.M - _)
    have p := R.pos
    field_simp
    linarith
  rw [first, show R.rate g a = R.rate g a - R.rate g u by rw [R.rate_high gr,sub_zero]]
  apply le_of_tendsto ((tendsto_const_nhds.add (R.tendsto_sum hf ha.le)).add (R.tendsto_sum hg hu))
  filter_upwards [eventually_gt_atTop 0] with k hk
  apply R.c.test z ha.le hu (ha.trans_le hu) fr gr hk
  -- Explicit congruence saves kernel defeq.
  refine (tendsto_mean O pos (hf.sup hg)).congr fun w => ?_
  exact congrArg (fun k : Score (L w.2) => k.mean / den (L w.2)) (Pi.sup_apply f g w.2)

theorem call (pos : 0 < den A) (hf : d.U.SBounded f) (a) :
    R.rate f a ≤ callPayoff (O.score f).law a / den A := by
  have h := R.tests O pos (.constant a) hf a
  rw [R.constant, inf_idem, Score.mean_constant,
    O.score_sup (.constant a) hf, O.score_constant,sup_comm] at h
  rw [show rk (⊤ : R.M) = den R.M from rfl, mul_div_cancel_left₀ _ R.pos.ne'] at h
  rw [Score.callPayoff_eq (O.score_bounded hf).l2.l1, show rk (⊤ : A) = den A from rfl,
    sub_div, mul_div_cancel_left₀ _ pos.ne']
  exact le_sub_iff_add_le'.mpr h

theorem basic [LiftResults] (mass : den A = den R.M) :
    BasicSignal d.U O.score R.hears where
  range h := R.range h
  mono := R.mono
  congr := R.congr
  constant := R.constant
  addConst := R.addConst
  scale := R.scale
  superadd := R.superadd
  tests hf hg a := by
    apply (div_le_div_iff_of_pos_right R.pos).mp
    rw [add_div]
    simpa only [rate,mass] using R.tests O (mass.symm ▸ R.pos) hf hg a
  call hf a := by
    apply (div_le_div_iff_of_pos_right R.pos).mp
    simpa only [rate,mass] using R.call O (mass.symm ▸ R.pos) hf a

end OAI.NumberTheory.Langlands.Search.Upper.Listener
