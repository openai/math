module

public import OAI.NumberTheory.Langlands.Search.Upper.Profile
public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.ScoreLimitBounded
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Limit signal

The raw restriction admits a level-sense limit at any rank-limit listener.
Bounded range, order for split tests, affine operations, superadditivity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper
open Filter Topology

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}

section
variable (d H b x)

abbrev Bay (z) (w) := RankIcc (bot_le : ⊥ ≤ port d H x z w)

def raw (z) (f : ∀ i, Score (L i)) (w) : Score (Bay d H x z w) :=
  (H w (f w.2)).slice bot_le

structure Listener (z) where
  c : Chronicle d H b x
  M : Type
  [lattice : CompleteLattice M]
  [ranked : Ranked M]
  [ok : CutOK M]
  pos : 0 < den M
  t : d.Ω → ℝ
  dest : RankLimit d.W (Bay d H x z) t M

end

namespace Listener
attribute [instance] lattice ranked ok

variable {z : ℝ} (R : Listener d H b x z) {f g : ∀ i, Score (L i)}

def hears (f) := R.dest.score (raw d H x z f)
def level (f) (t) := R.dest (fun w => (raw d H x z f w).ge t)

theorem amount :
    Tendsto (fun w => R.t w * rk (port d H x z w)) d.W.f (𝓝 (den R.M)) := by
  have h := R.dest.tendsto_rk ⊤
  rw [TopHomClass.map_top] at h
  refine h.congr' (.of_forall fun w => ?_)
  congr 1
  change rk (⊤ : RankIcc _) = _
  simp [RankIcc.rk_eq]

theorem convert {s : d.Ω → ℝ} {r}
    (h : Tendsto (fun w => s w / rk (port d H x z w)) d.W.f (𝓝 r)) :
    Tendsto (fun w => R.t w * s w) d.W.f (𝓝 (den R.M * r)) := by
  refine (R.amount.mul h).congr' ?_
  filter_upwards [(R.c.conditions z).pos] with w pos
  rw [mul_assoc,mul_div_cancel₀ _ pos.ne']

theorem rk_level (f t) :
    rk (R.level f t) = den R.M * D d H x f z t := by
  apply tendsto_nhds_unique (R.dest.tendsto_rk _)
  refine (R.convert (R.c.tendsto_D f z t)).congr' (.of_forall fun w => ?_)
  simp [raw, RankIcc.rk_eq, inf_comm]

theorem level_top {a u} (hf : ∀ᶠ i in d.U.f, (f i).InRange a u)
    {t} (ht : t < a) : R.level f t = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [R.rk_level, R.c.D_one z hf ht, mul_one]

theorem level_bot {a u} (hf : ∀ᶠ i in d.U.f, (f i).InRange a u)
    {t} (ht : u < t) : R.level f t = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  simp [R.rk_level, R.c.D_zero z hf ht]

theorem has (hf : d.U.SBounded f) :
    R.dest.HasScore (raw d H x z f) (R.hears f) := by
  obtain ⟨a,u,hf⟩ := hf
  rw [hears, RankLimit.hasScore_iff]
  exact ⟨top_unique (le_iSup_of_le (a-1) (R.level_top hf (by linarith)).ge),
    bot_unique (iInf_le_of_le (u+1) (R.level_bot hf (by linarith)).le)⟩

theorem range {a u} (hf : ∀ᶠ i in d.U.f, (f i).InRange a u) :
    (R.hears f).InRange a u := by
  have h := R.has ⟨_,_,hf⟩
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot, h.ge_eq, h.gt_eq]
  exact ⟨top_unique (le_iInf₂ fun _ ht => (R.level_top hf ht).ge),
    bot_unique (iSup₂_le fun _ ht => (R.level_bot hf ht).le)⟩

theorem bounded (hf : d.U.SBounded f) : (R.hears f).Bounded := by
  obtain ⟨_,_,hf⟩ := hf
  exact (R.range hf).bounded

theorem congr (hf : d.U.SBounded f) (h : ∀ᶠ i in d.U.f, f i = g i) :
    R.hears f = R.hears g := by
  refine ((R.has hf).congr ?_).score_eq.symm
  filter_upwards [send h] with w hw
  rw [raw,raw,hw]

theorem constant (a) : R.hears (fun _ => .constant a) = .constant a :=
  let h := R.range (f := fun _ => .constant a) (.of_forall fun _ => ⟨le_refl _,le_refl _⟩)
  le_antisymm h.2 h.1

private theorem gap_cut {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    (p x y : M) : gap (RankIcc.cut (bot_le : ⊥ ≤ p) x) (RankIcc.cut bot_le y) =
      gap (p ⊓ x) y := by
  simp [gap,RankIcc.rk_eq,inf_left_comm,inf_comm]

theorem mono (hf : d.U.SBounded f) (hg : d.U.SBounded g)
    (hs : ∀ᶠ i in d.U.f, Split (f i)) (h : ∀ᶠ i in d.U.f, f i ≤ g i) :
    R.hears f ≤ R.hears g := by
  obtain ⟨_,_,fh,gh⟩ := hf.common hg
  intro u
  rw [(R.has hf).ge_eq, (R.has hg).ge_eq]
  refine le_iInf₂ fun s hs' => ?_
  obtain ⟨t,hst,htu⟩ := exists_between hs'
  refine iInf₂_le_of_le t htu (R.dest.le_iff.mpr ?_)
  have via := send (fh.and (gh.and (hs.and h)))
  have o := (R.c.conditions z).order (f := fun w => f w.2) (g := fun w => g w.2) via s t hst
  simpa only [raw,Score.ge_slice,gap_cut,mul_zero] using R.convert o

variable [LiftResults]

theorem superadd (hf : d.U.SBounded f) (hg : d.U.SBounded g) :
    R.hears f + R.hears g ≤ R.hears (f + g) := by
  apply ((R.has hf).add (R.has hg)).le (R.has (hf.add hg))
  obtain ⟨_,_,hf,hg⟩ := hf.common hg
  filter_upwards [R.c.input.lift, send hf, send hg] with w lift h k
  simp only [raw,Pi.add_apply,lift.props.add h.l2 k.l2]
  exact Score.add_slice_le_slice_add _ _ (port d H x z w)

theorem addConst (hf : d.U.SBounded f) (a) :
    R.hears (fun i => (f i).addConst a) = (R.hears f).addConst a := by
  have half {f} (hf : d.U.SBounded f) (a) :
      (R.hears f).addConst a ≤ R.hears (fun i => (f i).addConst a) := by
    have h := R.superadd hf (.constant a)
    rw [R.constant] at h
    simp only [Score.addConst_eq_add]
    exact h
  refine le_antisymm ?_ (half hf a)
  have h := half (hf.addConst a) (-a)
  simp only [Score.addConst_addConst,add_neg_cancel, Score.addConst_zero] at h
  intro t
  simpa using h (t-a)

theorem scale (hf : d.U.SBounded f) (a) :
    R.hears (fun i => (f i).scale a) = (R.hears f).scale a := by
  rcases le_or_gt a 0 with h|h
  · simp only [Score.scale_neg_or_zero _ h]
    exact R.constant 0
  apply ((R.has hf).scale (tendsto_const_nhds (x := a))).congr _ |>.score_eq
  obtain ⟨_,_,hf⟩ := hf
  filter_upwards [R.c.input.lift, send hf] with w lift hw
  ext t
  simp [raw,lift.props.scale hw.l2,Score.ge_scale _ h]

end Listener

end OAI.NumberTheory.Langlands.Search.Upper
