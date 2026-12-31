module

public import OAI.NumberTheory.Langlands.Compress
public import OAI.NumberTheory.Langlands.Mor.Canopy
public import OAI.NumberTheory.Langlands.PrismBelow
import OAI.NumberTheory.Langlands.Score.JoinedScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Certificates from a root through horizontal quotients

Target open levels are majorized by a join of projected open levels, over
all recognized root tests which project to minorants of the source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {J J' : Ac.{0}} [Abel J] [Measured J] [LengthComplete J]
  [Abel J'] [Measured J'] [LengthComplete J']
  {x y : J} {x' y' : J'}
  {D : Degree (Sb x)} {E : Degree (Sb x')}
  (C : Compress D E) (p : Mor x y) (q : Mor x' y')

def cloud (f : Score (Sb y)) (t : ℝ) : Sb x' :=
  ⨆ a, ⨆ (_ : C.Rec a), ⨆ (_ : ∀ s, p.push (a.ge s) ≤ f.ge s), (C.S a).gt t

def Cert (f : Score (Sb y)) (f' : Score (Sb y')) : Prop :=
  ∀ t, f'.gt t ≤ q.push (cloud C p f t)

variable {C p q}
  {f g : Score (Sb y)} {f' g' : Score (Sb y')} {a : Score (Sb x)}

lemma gt_le_cloud (ha : C.Rec a) (h : ∀ s, p.push (a.ge s) ≤ f.ge s) (t) :
    (C.S a).gt t ≤ cloud C p f t :=
  le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le h le_rfl))

lemma cloud_mono (h : f ≤ g) (t) : cloud C p f t ≤ cloud C p g t :=
  iSup₂_le fun _ ha => iSup_le fun he => gt_le_cloud ha (fun s => (he s).trans (h s)) _

namespace Cert

lemma of_single (ha : C.Rec a) (h : ∀ s, p.push (a.ge s) ≤ f.ge s)
    (h' : ∀ s, f'.gt s ≤ q.push ((C.S a).gt s)) :
    Cert C p q f f' :=
  fun t => (h' t).trans (q.push_mono (gt_le_cloud ha h t))

lemma constant (he : q.Epic) (c : ℝ) : Cert C p q (.constant c) (.constant c) := by
  refine of_single (C.rec_constant c) ?_ ?_
  · intro t
    simp only [Score.ge_constant]
    split <;> simp
  · intro t
    simp only [C.constant, Score.gt_constant]
    split <;> simp [he.range]

lemma sup (hf : Cert C p q f f') (hg : Cert C p q g g') :
    Cert C p q (f ⊔ g) (f' ⊔ g') := by
  intro t
  rw [Score.gt_sup]
  exact sup_le ((hf t).trans (q.push_mono (cloud_mono le_sup_left _)))
    ((hg t).trans (q.push_mono (cloud_mono le_sup_right _)))

lemma lub {ι : Type} [Nonempty ι] {F : ι → Score (Sb y)} {F' : ι → Score (Sb y')}
    (h : ∀ i, Cert C p q (F i) (F' i))
    (hf : IsLUB (Set.range F) f) (hf' : IsLUB (Set.range F') f') :
    Cert C p q f f' := by
  intro t
  rw [Score.gt_of_joined hf']
  exact iSup_le fun i => (h i t).trans
    (q.push_mono (cloud_mono (hf.1 (Set.mem_range_self _)) _))

lemma addConst (hf : Cert C p q f f') (c : ℝ) :
    Cert C p q (f.addConst c) (f'.addConst c) := by
  intro t
  rw [Score.gt_addConst]
  refine (hf _).trans (q.push_mono (iSup₂_le fun a ha => iSup_le fun h => ?_))
  rw [← Score.gt_addConst, ← C.addConst (C.rec_bounded ha)]
  exact gt_le_cloud (C.rec_addConst ha c) (by simpa only [Score.ge_addConst] using fun s => h (s-c)) _

lemma canopy_le_cloud (hf : Cert C p q f f') {T t : ℝ}
    (hker : q.ker ≤ cloud C p f t) :
    (q.canopy T f').gt t ≤ cloud C p f t := by
  have h := q.pull_mono (hf t)
  rw [Mor.pull_push, sup_eq_left.mpr hker] at h
  rw [Mor.gt_canopy]
  exact inf_le_left.trans h

end Cert

/-- A head test puts the target kernel in all clouds by dilation. -/
lemma le_cloud_of_head (ha : C.Rec a) (hk : a.gt 0 ≤ p.ker)
    (hf : 0 ≤ f) (t : ℝ) :
    (C.S a).gt 0 ≤ cloud C p f t := by
  rw [Score.gt_eq]
  refine iSup₂_le fun s hs => ?_
  obtain ⟨m,hm,ht⟩ : ∃ m : ℝ, 0 < m ∧ t / m ≤ s := by
    refine ⟨max 1 (t/s), by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm, ← div_le_iff₀ hs]
    exact le_max_right ..
  refine le_trans ((C.S a).gt_antitone ht) ?_
  rw [← Score.gt_scale _ hm, ← C.scale (C.rec_bounded ha)]
  refine gt_le_cloud (C.rec_scale ha m) ?_ _
  intro u
  by_cases hu : u ≤ 0
  · exact le_trans (by simp [Score.zero_def, hu]) (hf u)
  rw [Mor.push_le_iff, Score.ge_scale _ hm]
  exact (a.ge_le_gt (div_pos (not_le.mp hu) hm)).trans (hk.trans (p.ker_le_pull _))

open Filter

lemma fades_cloud (hz : 0 ≤ f) (t : ℝ) :
    Fades atTop (cloud C (p) f t)
      (fun N => (C.S ((p).canopy N f)).ge t) := by
  refine Fades.iSup fun a => Fades.iSup fun ha => Fades.iSup fun he =>
    Fades.of_eventually ?_
  obtain ⟨_,u,_,hau⟩ := C.rec_bounded ha
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (0:ℝ)] with N hN hN'
  refine ((C.S a).gt_le_ge t).trans ?_
  exact C.mono_rec ha ((p).canopy_range hz hN').bounded
    ((p).le_canopy (hau.trans (Score.constant_mono hN)) he) t

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
