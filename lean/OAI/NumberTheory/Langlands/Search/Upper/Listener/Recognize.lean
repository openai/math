module

public import OAI.NumberTheory.Langlands.Search.Upper.Listener.Payoff
import OAI.Combinatorics.Langlands.RankUltra
import OAI.NumberTheory.Langlands.ScoreLimitBounded
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Search.RouteFacts
import OAI.Probability.Langlands.Call

/-!
# Recognition by credit

Use listeners also at nonzero heights. Rate times E decreases in height
(track right-sum representation). If credit approaches the source rate, the
rate bound is saturated at every height (a gap would persist on an interval).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper.Listener

open Combinatorics.Langlands Probability.Langlands
open Filter Topology Finset

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}
  {z : ℝ} (R : Listener d H b x z) {f g : ∀ i, Score (L i)}

private theorem exists_listener (c : Chronicle d H b x) (z) :
    Nonempty (Listener d H b x z) := by
  let B := Bay d H x z
  let t := fun w => (den (B w))⁻¹
  have p : ∀ᶠ w in d.W.f, 0 < den (B w) := by
    simpa [den,B,RankIcc.rk_eq] using (c.conditions z).pos
  have h : ∀ᶠ w in d.W.f, t w * rk (⊤ : B w) = 1 :=
    p.mono fun _ hw => inv_mul_cancel₀ hw.ne'
  have : RankUltraBound d.W B t :=
    .of_top (p.mono fun _ hw => inv_nonneg.mpr hw.le) ⟨_,h.mono fun _ hw => hw.le⟩
  let R := RankUltra.lim d.W B t
  refine ⟨{ c, M := RankUltra d.W B t, t, dest := R, pos := ?_ }⟩
  have r := R.tendsto_rk ⊤
  rw [TopHomClass.map_top] at r
  exact lt_of_lt_of_eq zero_lt_one
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm)) r)

private def value (f a) := R.rate f a * E z

private theorem limit_value {l a u} (hf : ∀ᶠ i in d.U.f, (f i).InRange l u) (ha : a ≤ u) :
    Tendsto (fun k => rightSum (D d H x f z) a u k * E z) atTop (𝓝 (R.value f a)) := by
  have h := R.tendsto_sum ⟨_,_,hf⟩ ha
  rw [R.rate_high hf,sub_zero] at h
  exact h.mul tendsto_const_nhds

private theorem value_anti (hf : d.U.SBounded f) (a)
    {y} (R' : Listener d H b x y) (h : y ≤ z) : R.value f a ≤ R'.value f a := by
  obtain ⟨l,u,hf⟩ := hf
  have hf' := hf.mono fun _ hh => hh.mono le_rfl (le_max_left u a)
  have ha := le_max_right u a
  apply le_of_tendsto_of_tendsto' (R.limit_value hf' ha) (R'.limit_value hf' ha)
  intro k
  simp only [rightSum,mul_assoc,sum_mul,D]
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  rw [div_mul_cancel₀ _ (E_pos z).ne',div_mul_cancel₀ _ (E_pos y).ne']
  exact R.c.track_anti _ _ h

private theorem dominates (hf : d.U.SBounded f) (a) (n : ℕ) (hn : 0 < n) :
    1/n * ∑ j ∈ Finset.range n, track d H x f z (a+(j+1)/n) ≤ R.value f a := by
  have h := mul_le_mul_of_nonneg_right
    (R.sum_le hf (show a ≤ a+1 by linarith) hn) (E_pos z).le
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [rightSum, add_sub_cancel_left, one_mul, mul_assoc, sum_mul, D,
    div_mul_cancel₀ _ (E_pos z).ne', value] using h

omit [∀ w, CutOK (S w)] in
private theorem credit_range {a r} (h : Credit d H b x a f r) :
    ∃ u, ∀ᶠ i in d.U.f, (f i).InRange 0 u := by
  induction h with
  | single hw => exact ⟨_,hw.range⟩
  | ae _ e ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨u,(e.and h).mono fun _ ⟨hi,hr⟩ => hi ▸ hr⟩
  | add _ _ fh gh =>
    obtain ⟨u,fh⟩ := fh
    obtain ⟨v,gh⟩ := gh
    refine ⟨u+v, (fh.and gh).mono fun _ ⟨hi,hj⟩ => ?_⟩
    simpa only [Pi.add_apply, add_zero] using hi.add hj

variable [LiftResults]

private theorem value_add {a u v} (ha : 0 ≤ a)
    (hf : ∀ᶠ i in d.U.f, (f i).InRange 0 u) (hg : ∀ᶠ i in d.U.f, (g i).InRange 0 v) :
    R.value f a + R.value g a ≤ R.value (f+g) a := by
  have fh := R.range hf
  have gh := R.range hg
  have F : d.U.SBounded f := ⟨_,_,hf⟩
  have G : d.U.SBounded g := ⟨_,_,hg⟩
  unfold value rate
  rw [← add_mul, ← add_div]
  apply mul_le_mul_of_nonneg_right _ (E_pos z).le
  apply div_le_div_of_nonneg_right _ R.pos.le
  exact (Score.callPayoff_superadd fh.l2.l1 gh.l2.l1 fh.1 gh.1 ha).trans
    (Score.callPayoff_mono (fh.add gh).l2.l1 (R.bounded (F.add G)).l2.l1
      (R.superadd F G) _)

private theorem credit_pass (T : ∀ z, Listener d H b x z)
    {a r} (ha : 0 ≤ a) (h : Credit d H b x a f r) :
    Pass (d.g+1) (fun z => (T z).value f a) r := by
  induction h with
  | single hw =>
    exact (T 0).c.pass hw ha _ fun z => (T z).dominates ⟨_,_,hw.range⟩ a
  | add f g ih ig =>
    obtain ⟨_,fh⟩ := credit_range f
    obtain ⟨_,gh⟩ := credit_range g
    exact (ih.add ig).mono fun z => (T z).value_add ha fh gh
  | ae f h ih =>
    obtain ⟨_,fh⟩ := credit_range f
    apply ih.mono
    intro z
    unfold value rate
    rw [(T z).congr ⟨_,_,fh⟩ h]

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  {s : I → ℝ} (O : RankLimit d.U L s A)

private theorem saturation (pos : 0 < den A) (hf : d.U.SBounded f)
    {a} (ha : 0 ≤ a) (app : ∀ b' < callPayoff (O.score f).law a / den A,
      ∃ r > b', Credit d H b x a f r) :
    R.rate f a = callPayoff (O.score f).law a / den A := by
  let T (z) := (exists_listener R.c z).some
  have p : Pass (d.g+1) (fun z => (T z).value f a) (callPayoff (O.score f).law a / den A) := by
    apply Pass.approx
    intro y hy
    obtain ⟨r,hr,h⟩ := app y hy
    exact ⟨r,hr,credit_pass T ha h⟩
  apply le_antisymm (R.call O pos hf a)
  apply le_of_mul_le_mul_right _ (E_pos z)
  exact le_trans
    (p.saturate (fun t => mul_le_mul_of_nonneg_right ((T t).call O pos hf a) (E_pos t).le)
      (.inr (fun _ _ h => value_anti _ hf a _ h)) z).ge
    ((T z).value_anti hf a R le_rfl)

public theorem of_credit (mass : den A = den R.M)
    (hf : d.U.SBounded f) (nn : ∀ᶠ i in d.U.f, 0 ≤ f i) (sp : ∀ᶠ i in d.U.f, Split (f i))
    (app : ∀ a : ℝ, 0 ≤ a → ∀ b' < callPayoff (O.score f).law a / den A,
      ∃ r > b', Credit d H b x a f r) : Good d.U O.score R.hears f := by
  refine ⟨hf, ?_, fun hg => R.mono hf hg sp⟩
  have pos := mass.symm ▸ R.pos
  have hi (a) (ha : 0 ≤ a) : callPayoff (R.hears f).law a = callPayoff (O.score f).law a := by
    have e := R.saturation O pos hf ha (app a ha)
    rw [rate,mass] at e
    exact (div_left_inj' R.pos.ne').mp e
  obtain ⟨_,u,h⟩ := hf
  have h' : ∀ᶠ i in d.U.f, (f i).InRange 0 u :=
    (nn.and h).mono fun _ h => ⟨h.1,h.2.2⟩
  have F := R.range h'
  have G := O.score_inRange h'
  apply measure_ext_of_callPayoff F.l2.l1 G.l2.l1
  intro a
  rcases le_total 0 a with ha|ha
  · exact hi a ha
  have m := hi 0 le_rfl
  rw [Score.callPayoff_low F.l2.l1 F.1, Score.callPayoff_low G.l2.l1 G.1] at m
  simp only [mul_zero, sub_zero] at m
  unfold den at mass
  rw [Score.callPayoff_low F.l2.l1 ((Score.constant_mono ha).trans F.1),
    Score.callPayoff_low G.l2.l1 ((Score.constant_mono ha).trans G.1), m, mass]

end OAI.NumberTheory.Langlands.Search.Upper.Listener
