module

public import OAI.NumberTheory.Langlands.ScoreLimit
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Operations on uniformly bounded tests and their scores
-/

public section
namespace OAI.NumberTheory.Langlands
open Filter

variable {I : Type*} {U : UFrame I} {L : I → Type*} [∀ i, CompleteLattice (L i)]
  {f g : ∀ i, Score (L i)}

namespace UFrame.SBounded

lemma congr (hf : U.SBounded f) (h : ∀ᶠ i in U.f, f i = g i) : U.SBounded g := by
  obtain ⟨_,_,hf⟩ := hf
  exact ⟨_,_,(hf.and h).mono fun _ ⟨r,e⟩ => e ▸ r⟩

lemma common (hf : U.SBounded f) (hg : U.SBounded g) :
    ∃ a b, (∀ᶠ i in U.f, (f i).InRange a b) ∧ (∀ᶠ i in U.f, (g i).InRange a b) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨min a c, max b d,
    hf.mono fun _ h => h.mono (min_le_left ..) (le_max_left ..),
    hg.mono fun _ h => h.mono (min_le_right ..) (le_max_right ..)⟩

lemma constant (a) : U.SBounded (L := L) (fun _ => .constant a) :=
  ⟨a,a, .of_forall (fun _ => ⟨le_rfl,le_rfl⟩)⟩

lemma scale (hf : U.SBounded f) (a) : U.SBounded (fun i => (f i).scale a) := by
  obtain ⟨_,_,hf⟩ := hf
  exact ⟨_,_,hf.mono fun _ h => h.scale' a⟩

lemma addConst (hf : U.SBounded f) (a) : U.SBounded (fun i => (f i).addConst a) := by
  obtain ⟨_,_,hf⟩ := hf
  exact ⟨_,_,hf.mono fun _ h => h.addConst a⟩

variable [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]

lemma sup (hf : U.SBounded f) (hg : U.SBounded g) : U.SBounded (f ⊔ g) := by
  obtain ⟨_,_,hf,hg⟩ := hf.common hg
  exact ⟨_,_,(hf.and hg).mono fun _ h => h.1.sup h.2⟩

lemma inf (hf : U.SBounded f) (hg : U.SBounded g) : U.SBounded (f ⊓ g) := by
  obtain ⟨_,_,hf,hg⟩ := hf.common hg
  exact ⟨_,_,(hf.and hg).mono fun _ h => h.1.inf h.2⟩

lemma add (hf : U.SBounded f) (hg : U.SBounded g) : U.SBounded (f + g) := by
  obtain ⟨_,_,hf,hg⟩ := hf.common hg
  exact ⟨_,_,(hf.and hg).mono fun _ h => h.1.add h.2⟩

end UFrame.SBounded

namespace RankLimit

variable {c : I → ℝ} {M : Type*} [CompleteLattice M] [∀ i, Ranked (L i)] [Ranked M]
  (R : RankLimit U L c M)

lemma score_bounded (hf : U.SBounded f) : (R.score f).Bounded :=
  (R.hasScore hf).bounded hf

lemma score_inRange {a b} (hf : ∀ᶠ i in U.f, (f i).InRange a b) :
    (R.score f).InRange a b :=
  (R.hasScore ⟨_,_,hf⟩).inRange hf

lemma score_mono (hf : U.SBounded f) (hg : U.SBounded g) (h : ∀ᶠ i in U.f, f i ≤ g i) :
    R.score f ≤ R.score g :=
  (R.hasScore hf).le (R.hasScore hg) h

lemma score_constant (a) : R.score (fun _ => .constant a) = .constant a :=
  (R.hasScore_constant tendsto_const_nhds).score_eq

section
variable [∀ i, CutOK (L i)] [CutOK M]

lemma score_sup (hf : U.SBounded f) (hg : U.SBounded g) :
    R.score (f ⊔ g) = R.score f ⊔ R.score g :=
  ((R.hasScore hf).sup (R.hasScore hg)).score_eq

lemma score_inf (hf : U.SBounded f) (hg : U.SBounded g) :
    R.score (f ⊓ g) = R.score f ⊓ R.score g :=
  ((R.hasScore hf).inf (R.hasScore hg)).score_eq

lemma score_add (hf : U.SBounded f) (hg : U.SBounded g) :
    R.score (f + g) = R.score f + R.score g :=
  ((R.hasScore hf).add (R.hasScore hg)).score_eq

end

lemma score_scale (hf : U.SBounded f) (a) :
    R.score (fun i => (f i).scale a) = (R.score f).scale a :=
  ((R.hasScore hf).scale tendsto_const_nhds).score_eq

lemma score_addConst (hf : U.SBounded f) (a) :
    R.score (fun i => (f i).addConst a) = (R.score f).addConst a :=
  ((R.hasScore hf).addConst tendsto_const_nhds).score_eq

end RankLimit

end OAI.NumberTheory.Langlands
