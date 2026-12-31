module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Shade
public import OAI.NumberTheory.Langlands.IndepPair.Wound
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Union
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.IndepPair.Stripe

/-!
# Mixed wound scores on direct sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Topology.Langlands
open scoped RankMetric

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]
  (P : IndepPair L M N)

private theorem extend {a : L} {y : M} {s : N}
    (left : s ≤ P.left a) (prev : P.rect a y ≤ s)
    (x : L) (b : M) :
    (P.rect x y ⊔ s) ⊓ P.right b ≤
      P.rect x (y ⊓ b) ⊔ (s ⊓ P.right b) := by
  have le : P.rect x (y ⊓ b) ≤ P.right b :=
    inf_le_right.trans (OrderHomClass.monotone P.right inf_le_right)
  rw [← sup_inf_assoc_of_le _ le]
  refine le_inf ?_ inf_le_right
  calc
    _ ≤ (s ⊔ P.rect x y) ⊓ (P.left a ⊔ P.right b) := by
      rw [sup_comm s]
      exact inf_le_inf le_rfl le_sup_right
    _ ≤ _ := by
      rw [sup_inf_assoc_of_le _ (left.trans le_sup_left), P.rect_inf_stripe]
      exact sup_le le_sup_right (sup_le ((P.rect_mono inf_le_right le_rfl).trans
        (prev.trans le_sup_right)) le_sup_left)

/-- Intersection cuts through a single wound column. -/
theorem shadow [CutOK L] [CutOK M] [CutOK N] (x : ℝ → L) (F : Score M) (b : M) :
    P.wound x F ⊓ P.right b = ⨆ t, P.rect (x t) (F.ge t ⊓ b) := by
  refine le_antisymm ?_ (iSup_le fun t => le_inf
    ((P.rect_mono le_rfl inf_le_left).trans (P.rect_le_wound ..))
    (inf_le_right.trans (OrderHomClass.monotone P.right inf_le_right)))
  let := Ranked.metricSpace N
  refine le_of_tendsto ((tendsto_finset_sup _).inf_nhds tendsto_const_nhds)
    (.of_forall fun s => ?_)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert t s h ih =>
    rw [Finset.sup_insert]
    refine (extend P (a := ⨆ u ∈ s, x u) ?_ ?_ _ _).trans (sup_le (le_iSup_of_le t le_rfl) ih)
    · exact Finset.sup_le fun u hu => inf_le_left.trans (OrderHomClass.monotone P.left
        (le_iSup₂_of_le u hu le_rfl))
    · simp only [P.iSup_rect]
      exact iSup₂_le fun u hu =>
        (P.rect_mono le_rfl (F.ge_antitone (h u hu).le)).trans
          (Finset.le_sup (f := fun t => P.rect (x t) (F.ge t)) hu)

open _root_.MeasureTheory Filter _root_.Topology

variable [CutOK L] [CutOK M] [CutOK N] {ι : Type*} [Finite ι]

/-- Shape of a wound slot. -/
structure Phase (P : IndepPair L M N) (b : ι → L) (d : ι → ℝ → L) : Prop where
  cover : (⨆ i, b i) = ⊤
  direct : iSupIndep fun i => P.left (b i)
  mono (i) : Monotone (d i)
  le (i t) : d i t ≤ b i
  lo (i) {t} : t ≤ 0 → d i t = ⊥
  hi (i) : d i 1 = b i

def crescent (d : ι → ℝ → L) (X : ι → Score M) (t : ℝ) : N :=
  ⨆ i, P.wound (fun s => d i (s-t)) (X i)

namespace Phase

open Langlands

variable {P} {b : ι → L} {d : ι → ℝ → L} (h : Phase P b d)
  (X : ι → Score M)

include h

omit [CutOK L] [CutOK M] [CutOK N] [Finite ι] in
private theorem seed (i t) : P.rect (b i) ((X i).ge (t+1)) ≤ crescent P d X t := by
  unfold crescent
  refine le_iSup_of_le i ?_
  simpa [h.hi] using P.rect_le_wound (fun s => d i (s-t)) (X i) (t+1)

omit [CutOK N] [Finite ι] in
theorem full : (⨆ t, crescent P d X t) = ⊤ := by
  refine top_unique ?_
  suffices P.rect ⊤ ⊤ ≤ ⨆ t, crescent P d X t by simpa
  rw [← h.cover, P.iSup_rect]
  refine iSup_le fun i => ?_
  rw [← (X i).iSup_ge_eq_top, P.rect_iSup]
  exact iSup_le fun s => le_iSup_of_le (s-1) (by simpa using h.seed X i (s-1))

theorem empty : (⨅ t, crescent P d X t) = ⊥ := by
  let := Ranked.metricSpace N
  have lim (s : Finset ι) :
      Tendsto (fun t => s.sup fun i => P.right ((X i).ge t)) atTop (𝓝 ⊥) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert i s _ ih =>
      simpa using (P.rightHom.mapScore (X i)).tendsto_ge_atTop.sup_nhds ih
  let := Fintype.ofFinite ι
  refine bot_unique (ge_of_tendsto (lim Finset.univ) (.of_forall fun t => ?_))
  refine iInf_le_of_le t (iSup_le fun i => P.wound_le fun s => ?_)
  rcases lt_or_ge s t with k|k
  · simp [h.lo _ (sub_nonpos.mpr k.le)]
  exact Finset.le_sup_of_le (Finset.mem_univ i) (inf_le_right.trans
    (OrderHomClass.monotone P.right ((X i).ge_antitone k)))

omit [CutOK L] [CutOK M] [CutOK N] [Finite ι] in
theorem anti : Antitone (crescent P d X) :=
  fun _ _ k => iSup_mono fun i => P.wound_mono (fun _ => h.mono i
    (sub_le_sub_left k _)) le_rfl

/-- Wound score. Closed envelope of crescent levels. -/
def moon (h : Phase P b d) (X : ι → Score M) : Score N :=
  Score.ofAntitone _ (h.anti X) (h.full X) (h.empty X)

theorem crescent_le (t) : crescent P d X t ≤ (h.moon X).ge t :=
  le_iInf₂ fun _ lt => h.anti X lt.le

theorem moon_le {s t} (lt : s < t) : (h.moon X).ge t ≤ crescent P d X s :=
  iInf₂_le s lt

theorem moon_ae : (h.moon X).ge =ᵐ[volume] crescent P d X := by
  let := Ranked.metricSpace N
  have : ∀ᵐ t ∂volume, ContinuousAt (crescent P d X) t :=
    (rank_countable_discont (h.anti X)).measure_zero volume
  exact this.mono fun t k => tendsto_nhds_unique
    (Score.tendsto_nhdsLT_iInf (h.anti X) t) k.continuousWithinAt

theorem moon_cast (i) {B} (x : (X i).L2) (le : (X i).pair (X i) ≤ B) :
    Cast P (b i) B (h.moon X) :=
  ⟨_, x, le, fun t => (h.seed X i t).trans (h.crescent_le X _)⟩

/-- Shadow with all columns combined. -/
private theorem mixed (t : ℝ) (y : M) :
    crescent P d X t ⊓ P.right y = ⨆ i, ⨆ s, P.rect (d i (s-t)) ((X i).ge s ⊓ y) := by
  have k (i) := P.wound_le_left (X i) (fun s => h.le i (s-t))
  rw [crescent, ← P.top_rect, ← h.cover, P.iSup_rect,
    h.direct.meet (z := fun i => P.rect (b i) y) k (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  rw [IndepPair.rect, ← inf_assoc, inf_eq_left.mpr (k i), shadow]

theorem moon_add (Y : Score M) :
    h.moon (fun i => X i + Y) = h.moon X + P.rightHom.mapScore Y := by
  refine Score.ext_gt fun t => ?_
  rw [Score.gt_add, moon, Score.gt_ofAntitone]
  refine le_antisymm (iSup₂_le fun r hr => iSup_le fun i => P.wound_le fun s => ?_)
    (iSup₂_le fun p hp => ?_)
  · obtain ⟨u,tu,ur⟩ := exists_between hr
    have lt : s-r+u < s := by linarith
    refine (P.rect_mono le_rfl ((X i + Y).ge_le_gt lt)).trans ?_
    rw [Score.gt_add, P.rect_iSup]
    refine iSup_le fun p => ?_
    rw [P.rect_iSup]
    refine iSup_le fun hp => le_iSup₂_of_le (p.1 - (s-r), p.2) (by dsimp; linarith) ?_
    exact le_inf (((P.rect_mono (by simp) inf_le_left).trans
      (P.rect_le_wound (fun x => d i (x - (p.1 - (s-r)))) (X i) p.1)).trans
        ((le_iSup_of_le i le_rfl).trans (h.crescent_le X _)))
      ((P.rect_mono le_rfl inf_le_right).trans inf_le_right)
  · obtain ⟨u,tu,up⟩ := exists_between hp
    change (h.moon X).ge p.1 ⊓ P.right (Y.ge p.2) ≤ _
    refine (inf_le_inf (h.moon_le X (sub_lt_iff_lt_add.mpr up)) le_rfl).trans ?_
    rw [h.mixed X]
    refine le_iSup₂_of_le u tu (iSup_mono fun i => iSup_le fun s => ?_)
    refine le_trans ?_ (P.rect_le_wound _ _ (s+p.2))
    refine P.rect_mono (by rw [sub_sub_eq_add_sub]) ?_
    rw [Score.ge_eq_iInf_gt (X i + Y)]
    refine le_iInf₂ fun v lv => ?_
    rw [Score.gt_add]
    exact le_iSup₂_of_le (s,p.2) lv le_rfl

theorem shade_iff (D : Degree N) (c : ℝ) : Shade D c (h.moon X) ↔
    Reserve (-D.total) c (fun t => -(D (crescent P d X t))) := by
  unfold Shade Reserve
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  have eq : (fun t => -(D ((h.moon X).ge t))) =ᵐ[volume] (fun t => -(D (crescent P d X t))) :=
    (h.moon_ae X).fun_comp (fun x => -(D x))
  rw [eIntegral_congr_ae (ae_restrict_of_ae eq)]

/-- Reserve for adding a clear static tag to the label markers in a winding.
The loss from clipping is controlled by second moments times the full-slot
height `-D.total`. -/
theorem reserve {D : Degree N}
    (m : rk (⊤ : M) = 1) (np : ∀ x, D x ≤ 0)
    (cyl : ∀ t, ∃ a, D.hn.ge t = P.left a)
    (sunny : Sunny D) {B c : ℝ}
    (x : ∀ i, (X i).L2) (bx : ∀ i, (X i).pair (X i) ≤ B) {Y : Score M}
    (y : Y.L2) (by' : Y.pair Y ≤ B)
    (clear : ∀ t, ↑(rk (Y.ge t) * D.total) ≤ D (P.right (Y.ge t)))
    (bound : Reserve (-D.total) c (fun t => -(D (crescent P d X t)))) :
    Reserve (-D.total) (c + (1 + B) * (1 + 20 * Real.pi) * -D.total)
      (fun t => -(D (crescent P d (fun i => X i + Y) t))) := by
  rw [← h.shade_iff] at bound ⊢
  rw [moon_add]
  exact shade_static h.cover m np cyl sunny (fun i => h.moon_cast X i (x i) (bx i))
    bound y by' clear

end Phase

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
