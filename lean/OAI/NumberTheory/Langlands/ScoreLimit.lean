module

public import OAI.NumberTheory.Langlands.RankLimit
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Limits of scores: level calculus

For `R : RankLimit U L c M`, `R.HasScore f F` means that the scores `f i` limit to
the score `F`: at each level the image of the cuts lies between the strict and
closed upper cuts of `F`. This characterizes the left regularization of levelwise
limits; at continuity levels the cuts pass to the limit exactly, while in general
there are comparison rules. One can use `R.score f` as the limit itself (zero by
default if no limit).

See P1 measurements:flags:pass, measurements:lem:limit.
-/

@[expose] public section

noncomputable section

open Filter hiding map_top map_bot
open Set Topology

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {U : UFrame I} {L : I → Type*} [∀ i, CompleteLattice (L i)]

/-- Uniformly range-bounded along `U`. -/
def UFrame.SBounded (U : UFrame I) (f : ∀ i, Score (L i)) : Prop :=
  ∃ a b : ℝ, ∀ᶠ i in U.f, (f i).InRange a b

namespace RankLimit

variable {c : I → ℝ} {M : Type*} [CompleteLattice M] [∀ i, Ranked (L i)] [Ranked M]
  (R : RankLimit U L c M)

structure HasScore (f : ∀ i, Score (L i)) (F : Score M) : Prop where
  lower (t : ℝ) : F.gt t ≤ R (fun i => (f i).ge t)
  upper (t : ℝ) : R (fun i => (f i).ge t) ≤ F.ge t


open scoped Classical in
/-- Limit score (zero if it does not exist). -/
def score (f : ∀ i, Score (L i)) : Score M :=
  if h : ∃ F, R.HasScore f F then h.choose else 0

variable {f g : ∀ i, Score (L i)} {F G : Score M}

namespace HasScore

variable {R}

lemma lower_gt (h : R.HasScore f F) (t : ℝ) :
    F.gt t ≤ R (fun i => (f i).gt t) := by
  rw [F.gt_eq]
  exact iSup₂_le fun s hs => (h.lower s).trans
    (R.mono (Eventually.of_forall fun i => (f i).ge_le_gt hs))

lemma upper_gt (h : R.HasScore f F) (t : ℝ) :
    R (fun i => (f i).gt t) ≤ F.ge t :=
  le_trans (R.mono (Eventually.of_forall fun i => (f i).gt_le_ge t)) (h.upper t)

lemma ge_eq (h : R.HasScore f F) (t : ℝ) :
    F.ge t = ⨅ s, ⨅ (_ : s < t), R (fun i => (f i).ge s) := by
  apply le_antisymm
  · exact le_iInf₂ fun s hs => (F.ge_le_gt hs).trans (h.lower s)
  · rw [F.ge_eq t]
    exact iInf₂_mono fun s _ => h.upper s

lemma gt_eq (h : R.HasScore f F) (t : ℝ) :
    F.gt t = ⨆ s, ⨆ (_ : t < s), R (fun i => (f i).ge s) := by
  apply le_antisymm
  · rw [F.gt_eq t]
    exact iSup₂_mono fun s _ => h.lower s
  · exact iSup₂_le fun s hs => (h.upper s).trans (F.ge_le_gt hs)


/-- To check a limit it suffices to sandwich at dense levels, even with an extra gap. -/
lemma of_sandwich {D : Set ℝ} (hd : Dense D)
    (hl : ∀ t ∈ D, ∀ s ∈ D, t < s → F.gt s ≤ R (fun i => (f i).ge t))
    (hu : ∀ t ∈ D, ∀ s ∈ D, t < s → R (fun i => (f i).ge s) ≤ F.ge t) :
    R.HasScore f F := by
  constructor
  · intro t
    rw [F.gt_eq]
    refine iSup₂_le fun s hts => ?_
    obtain ⟨a, ha, hta, has⟩ := hd.exists_between hts
    obtain ⟨b, hb, hab, hbs⟩ := hd.exists_between has
    exact (F.gt_antitone hbs.le).trans ((hl a ha b hb hab).trans
      (R.mono (Eventually.of_forall fun i => (f i).ge_antitone hta.le)))
  · intro t
    rw [F.ge_eq]
    refine le_iInf₂ fun s hst => ?_
    obtain ⟨a, ha, hsa, hat⟩ := hd.exists_between hst
    obtain ⟨b, hb, hab, hbt⟩ := hd.exists_between hat
    exact (R.mono (Eventually.of_forall fun i => (f i).ge_antitone hbt.le)).trans
      ((hu a ha b hb hab).trans (F.ge_antitone hsa.le))

lemma lower_moving (h : R.HasScore f F) {t : ℝ} {a : I → ℝ}
    (ha : Tendsto a U.f (𝓝 t)) :
    F.gt t ≤ R (fun i => (f i).gt (a i)) := by
  rw [h.gt_eq]
  refine iSup₂_le fun s hts => R.mono ?_
  filter_upwards [ha.eventually (gt_mem_nhds hts)] with i hi
  exact (f i).ge_le_gt hi


lemma upper_moving (h : R.HasScore f F) {t : ℝ} {a : I → ℝ}
    (ha : Tendsto a U.f (𝓝 t)) :
    R (fun i => (f i).ge (a i)) ≤ F.ge t := by
  rw [h.ge_eq]
  refine le_iInf₂ fun s hst => R.mono ?_
  filter_upwards [ha.eventually (lt_mem_nhds hst)] with i hi
  exact (f i).ge_antitone (le_of_lt hi)

lemma le (hf : R.HasScore f F) (hg : R.HasScore g G) (h : ∀ᶠ i in U.f, f i ≤ g i) :
    F ≤ G := by
  intro t
  rw [hf.ge_eq, hg.ge_eq]
  exact iInf₂_mono fun s _ => R.mono (h.mono fun i hi => hi s)

lemma congr (hf : R.HasScore f F) (h : ∀ᶠ i in U.f, f i = g i) : R.HasScore g F := by
  have h' (t : ℝ) : R (fun i => (f i).ge t) = R (fun i => (g i).ge t) := by
    apply R.congr
    filter_upwards [h] with i hi
    rw [hi]
  exact ⟨fun t => h' t ▸ hf.lower t, fun t => h' t ▸ hf.upper t⟩

lemma unique (h : R.HasScore f F) (h' : R.HasScore f G) : F = G :=
  le_antisymm (h.le h' (Eventually.of_forall fun _ => le_rfl))
    (h'.le h (Eventually.of_forall fun _ => le_rfl))

lemma score_eq (h : R.HasScore f F) : R.score f = F := by
  rw [score, dite_eq_left ⟨F, h⟩]
  exact unique (Exists.choose_spec _) h

end HasScore


lemma hasScore_of_exists (h : ∃ F, R.HasScore f F) : R.HasScore f (R.score f) := by
  obtain ⟨F, h⟩ := h
  rw [h.score_eq]
  exact h

lemma hasScore_iff :
    R.HasScore f (R.score f) ↔
      (⨆ t, R (fun i => (f i).ge t)) = ⊤ ∧ (⨅ t, R (fun i => (f i).ge t)) = ⊥ := by
  constructor
  · intro h
    refine ⟨top_unique ?_, bot_unique ?_⟩
    · rw [← (R.score f).iSup_gt_eq_top]
      exact iSup_mono h.lower
    · rw [← (R.score f).iInf_ge_eq_bot]
      exact iInf_mono h.upper
  · rintro ⟨ht, hb⟩
    let A (t : ℝ) := R (fun i => (f i).ge t)
    have ha : Antitone A := fun s t h => R.mono
      (Eventually.of_forall fun i => (f i).ge_antitone h)
    refine R.hasScore_of_exists ⟨Score.ofAntitone A ha ht hb, ?_, ?_⟩
    · intro t
      rw [Score.gt_ofAntitone]
      exact iSup₂_le fun s hs => ha hs.le
    · intro t
      exact le_iInf₂ fun s hs => ha hs.le


lemma hasScore_constant {a : I → ℝ} {b : ℝ} (h : Tendsto a U.f (𝓝 b)) :
    R.HasScore (fun i => .constant (a i)) (.constant b) := by
  apply HasScore.of_sandwich dense_univ
  · intro t _ s _ hts
    refine ((Score.constant b).gt_le_ge s).trans ?_
    rw [Score.ge_constant]
    split
    · rename_i hs
      rw [← map_top R]
      apply R.mono
      filter_upwards [h.eventually (lt_mem_nhds (hts.trans_le hs))] with i hi
      rw [Score.ge_constant, ite_eq_left (le_of_lt hi)]
      exact le_top
    · exact bot_le
  · intro t _ s _ hts
    rw [Score.ge_constant]
    split
    · exact le_top
    · rename_i ht
      rw [← map_bot R]
      apply R.mono
      filter_upwards [h.eventually (gt_mem_nhds ((lt_of_not_ge ht).trans hts))] with i hi
      rw [Score.ge_constant, ite_eq_right (not_le.mpr hi)]
      exact bot_le

lemma hasScore_zero : R.HasScore (fun _ => 0) 0 :=
  R.hasScore_constant tendsto_const_nhds

lemma hasScore_ind (x : ∀ i, L i) :
    R.HasScore (fun i => .ind (x i)) (.ind (R x)) := by
  have h (t : ℝ) : R (fun i => (Score.ind (x i)).ge t) = (Score.ind (R x)).ge t := by
    simp only [Score.ge_ind]
    split
    · exact map_top R
    · split
      · rfl
      · exact map_bot R
  exact ⟨fun t => le_trans ((Score.ind (R x)).gt_le_ge t) (h t).ge, fun t => (h t).le⟩


lemma hasScore_squeeze (hf : R.HasScore f F) (hg : R.HasScore g G)
    {e : ∀ i, Score (L i)}
    (hl : ∀ᶠ i in U.f, f i ≤ e i) (hu : ∀ᶠ i in U.f, e i ≤ g i) :
    R.HasScore e (R.score e) := by
  rw [hasScore_iff]
  refine ⟨top_unique ?_, bot_unique ?_⟩
  · rw [← F.iSup_gt_eq_top]
    exact iSup_mono fun t => (hf.lower t).trans (R.mono (hl.mono fun i h => h t))
  · rw [← G.iInf_ge_eq_bot]
    exact iInf_mono fun t => le_trans (R.mono (hu.mono fun i h => h t)) (hg.upper t)

lemma hasScore (hf : U.SBounded f) : R.HasScore f (R.score f) := by
  obtain ⟨a, b, h⟩ := hf
  exact R.hasScore_squeeze
    (R.hasScore_constant (tendsto_const_nhds (x := a)))
    (R.hasScore_constant (tendsto_const_nhds (x := b)))
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

variable {R}

lemma HasScore.inRange (hf : R.HasScore f F) {a b : ℝ}
    (h : ∀ᶠ i in U.f, (f i).InRange a b) : F.InRange a b :=
  ⟨(R.hasScore_constant tendsto_const_nhds).le hf (h.mono fun _ hi => hi.1),
   hf.le (R.hasScore_constant tendsto_const_nhds) (h.mono fun _ hi => hi.2)⟩

lemma HasScore.bounded (hf : R.HasScore f F) (h : U.SBounded f) : F.Bounded :=
  let ⟨a, b, h⟩ := h
  ⟨a, b, hf.inRange h⟩


variable [∀ i, CutOK (L i)] [CutOK M]

lemma HasScore.sup (hf : R.HasScore f F) (hg : R.HasScore g G) :
    R.HasScore (fun i => f i ⊔ g i) (F ⊔ G) := by
  have h (t : ℝ) : R (fun i => (f i ⊔ g i).ge t) =
      R (fun i => (f i).ge t) ⊔ R (fun i => (g i).ge t) := map_sup R _ _
  constructor
  · intro t
    rw [Score.gt_sup, h]
    exact sup_le_sup (hf.lower t) (hg.lower t)
  · intro t
    rw [Score.ge_sup, h]
    exact sup_le_sup (hf.upper t) (hg.upper t)

lemma HasScore.inf (hf : R.HasScore f F) (hg : R.HasScore g G) :
    R.HasScore (fun i => f i ⊓ g i) (F ⊓ G) := by
  have h (t : ℝ) : R (fun i => (f i ⊓ g i).ge t) =
      R (fun i => (f i).ge t) ⊓ R (fun i => (g i).ge t) := map_inf R _ _
  constructor
  · intro t
    rw [Score.gt_inf, h]
    exact inf_le_inf (hf.lower t) (hg.lower t)
  · intro t
    rw [Score.ge_inf, h]
    exact inf_le_inf (hf.upper t) (hg.upper t)

end RankLimit
end OAI.NumberTheory.Langlands
