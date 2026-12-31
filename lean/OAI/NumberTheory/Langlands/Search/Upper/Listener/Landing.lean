module

public import OAI.NumberTheory.Langlands.Search.Upper.Listener
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.SliceLaw

/-!
# Second moments at listeners

First obtain convergence on full clips, then remove bottom clipping
using the one-sided square tail estimate. For split tests we can then
remove the top cap too.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper.Listener
open Filter Topology Real

private theorem bottom {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score L) {a b} (h : a ≤ b) :
    (F.clip a b).d2 (F ⊓ Score.constant b) = √(∫ y, max (a-y) 0 ^ 2 ∂F.law) := by
  have k := F.realizes.inf (F.grid.realizes_constant b)
  rw [Score.clip,(k.sup (F.grid.realizes_constant a)).d2 k,F.law_grid]
  have : ∀ y, max (min y b) a - min y b = max (a-y) 0 := by intro y; grind
  simp_rw [this]

private theorem top {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score L) (b : ℝ) :
    (F ⊓ Score.constant b).d2 F = √(∫ y, max (y-b) 0 ^ 2 ∂F.law) := by
  rw [Score.d2_comm,F.realizes.d2 (F.realizes.inf (F.grid.realizes_constant b)),F.law_grid]
  have : ∀ y, y - min y b = max (y-b) 0 := by intro y; grind
  simp_rw [this]

private theorem stable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)]
    [∀ i, Ranked (L i)] [∀ i, CutOK (L i)] {p : Filter I}
    {t : I → ℝ} (hn : ∀ᶠ i in p, 0 ≤ t i) {x : ℝ} (hx : 0 ≤ x)
    {f g : ∀ i, Score (L i)} (hf : ∀ᶠ i in p, (f i).L2) (hg : ∀ᶠ i in p, (g i).L2)
    (m : Tendsto (fun i => t i * (f i).pair (f i)) p (𝓝 x))
    (h : Tendsto (fun i => √(t i) * (f i).d2 (g i)) p (𝓝 0)) :
    Tendsto (fun i => t i * (g i).pair (g i)) p (𝓝 x) := by
  have m' : Tendsto (fun i => √(t i) * (f i).d2 0) p (𝓝 √x) := by
    refine m.sqrt.congr' ?_
    filter_upwards [hn] with i hi
    rw [sqrt_mul hi,← Score.d2_zero_sq,sqrt_sq (Score.d2_nonneg ..)]
  have n' : Tendsto (fun i => √(t i) * (g i).d2 0) p (𝓝 √x) := by
    apply m'.congr_dist
    apply squeeze_zero' (.of_forall (fun _ => dist_nonneg)) _ h
    filter_upwards [hf,hg] with i fi gi
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have z := Score.bounded_zero (L := L i) |>.l2
    have s := Score.d2_triangle fi gi z
    have r := Score.d2_triangle gi fi z
    rw [Score.d2_comm (g i) (f i)] at r
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (sqrt_nonneg _)
  nth_rw 1 [← sq_sqrt hx]
  refine (n'.pow 2).congr' ?_
  filter_upwards [hn] with i hi
  rw [mul_pow, sq_sqrt hi,Score.d2_zero_sq]

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}
  {z : ℝ} (R : Listener d H b x z) {f g : ∀ i, Score (L i)}

variable [LiftResults]

include R
private theorem rawL2 (hf : d.U.SBounded f) :
    ∀ᶠ w in d.W.f, (raw d H x z f w).L2 := by
  obtain ⟨_,_,hf⟩ := hf
  filter_upwards [R.c.input.lift,send hf] with w lift h
  exact (lift.props.l2 h.l2).slice _

public theorem capped {l u} (hf : ∀ᶠ i in d.U.f, (f i).InRange l u) :
    let cap := fun w => raw d H x z f w ⊓ Score.constant u
    R.dest.HasScore cap (R.hears f) ∧ (∀ᶠ w in d.W.f, (cap w).L2) ∧
      Tendsto (fun w => R.t w * (cap w).pair (cap w)) d.W.f
        (𝓝 ((R.hears f).pair (R.hears f))) := by
  intro cap
  let a := min l u
  have h : a ≤ u := min_le_right ..
  have range : ∀ᶠ i in d.U.f, (f i).InRange a u :=
    hf.mono fun _ h => h.mono (min_le_left ..) le_rfl
  have k : R.dest.HasScore cap (R.hears f) := by
    rw [← inf_eq_left.mpr (R.range range).2]
    exact (R.has ⟨_,_,hf⟩).inf (R.dest.hasScore_constant tendsto_const_nhds)
  have l2 : ∀ᶠ w in d.W.f, (cap w).L2 :=
    (R.rawL2 ⟨_,_,hf⟩).mono fun _ hw => hw.inf' (Score.bounded_constant _).l2
  refine ⟨k,l2,?_⟩
  let clip := fun w => (raw d H x z f w).clip a u
  have m : R.dest.HasScore clip (R.hears f) := by
    rw [← sup_eq_left.mpr (R.range range).1]
    exact k.sup (R.dest.hasScore_constant tendsto_const_nhds)
  have mr : ∀ᶠ w in d.W.f, (clip w).InRange a u :=
    .of_forall fun _ => Score.inRange_clip _ h
  refine stable R.dest.nonneg (Score.pair_self_nonneg _) (mr.mono fun _ h => h.l2) l2
    (m.pair_bounded m ⟨_,_,mr⟩ ⟨_,_,mr⟩) ?_
  have j := send range
  have tail := (R.convert ((R.c.conditions z).lower_tail (f := fun w => f w.2) j)).sqrt
  rw [mul_zero,sqrt_zero] at tail
  refine tail.congr' ?_
  filter_upwards [R.dest.nonneg] with w hw
  unfold clip cap
  rw [bottom _ h,sqrt_mul hw,raw]

public theorem second (hf : d.U.SBounded f) (sp : ∀ᶠ i in d.U.f, Split (f i)) :
    let r := raw d H x z f
    Tendsto (fun w => R.t w * (r w).pair (r w)) d.W.f (𝓝 ((R.hears f).pair (R.hears f))) := by
  have l2 := R.rawL2 hf
  obtain ⟨l,u,hf⟩ := hf
  obtain ⟨-,h,m⟩ := R.capped hf
  refine stable R.dest.nonneg (Score.pair_self_nonneg _) h l2 m ?_
  have j := send hf
  have s := send sp
  have tail := (R.convert ((R.c.conditions z).upper_tail (f := fun w => f w.2) j s)).sqrt
  rw [mul_zero,sqrt_zero] at tail
  refine tail.congr' ?_
  filter_upwards [R.dest.nonneg] with w hw
  rw [top,sqrt_mul hw,raw]

end OAI.NumberTheory.Langlands.Search.Upper.Listener
