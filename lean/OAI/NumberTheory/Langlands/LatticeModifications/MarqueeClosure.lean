module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.KioskCount
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws

/-!
# Upper mesh assembly

No cross-tile rigidity is needed: orient the gap *out* of each true
sample into a capturing object.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open CategoryTheory.Langlands

open Real Filter
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {x : Chip} {m : Micro} {l : m.Leaf}

variable {gear : Gears} {ε δ W : ℝ} (H : Funded h m gear x ε δ W)
  {ι : Type} {z : ι → Fin h.g → ℝ}
open ArchGrid

private lemma near {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {g : ℕ} {v : Fin g → ℝ} (hv : ‖v‖ ≤ L/2) :
    ∃ t : Booths g L d, ‖v - mid L t‖ ≤ d / 2 := by
  obtain ⟨t, ht⟩ := mid_near (⌊L/d⌋₊+1) hL hv
  use t
  rw [norm_sub_rev]
  refine ht.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [div_le_iff₀' (by positivity), ← div_le_iff₀ hd]
  push_cast
  exact (Nat.lt_floor_add_one _).le

private lemma sum_bound {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    (f : ι → A) (s : Finset ι) : rk (s.sup f) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    linarith [rk_sup_add_rk_inf (f i) (s.sup f), rk_nonneg (f i ⊓ s.sup f)]

include H in
private lemma house {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    (f : ι → A) {mass ℓ : ℝ} (hp : 0 ≤ mass) (hs : Side m ℓ)
    (hz : ∀ i, ‖z i‖ ≤ scale gear x m * ℓ / 2)
    (tile : ∀ {κ : Type} (p : κ → ι) {o}, (∀ i, ‖z (p i) - o‖ ≤ W/2) →
      ∃ a, rk a ≤ budget h m W δ * mass ∧ ∀ i, gap (f (p i)) a ≤ ε * mass) :
    ∃ a, rk a ≤ (1+ε) * factor gear x m ℓ * mass ∧ ∀ i, gap (f i) a ≤ ε * mass := by
  let L := scale gear x m * ℓ
  have hL : 0 < L := mul_pos (scale_pos ..) hs.pos
  let piece (t : Booths h.g L W) := {i // ‖z i - mid L t‖ ≤ W/2}
  choose a ha hf using fun t => tile (fun i : piece t => i.1) (fun i => i.2)
  refine ⟨Finset.univ.sup a, (sum_bound ..).trans ?_, fun i => ?_⟩
  · refine le_trans (Finset.sum_le_sum (fun t _ => ha t)) ?_
    rw [Finset.sum_const, nsmul_eq_mul, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.rank _ hs) hp
  · obtain ⟨t,ht⟩ := near hL H.tile (hz i)
    exact le_trans (gap_anti_right (Finset.le_sup (f := a) (Finset.mem_univ t)) _)
      (hf t ⟨i,ht⟩)

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {q : Vocalist R p C}

variable (hv : q.Valid)
include H hv

omit H in
private lemma rank_leaf (T : h.Songs p m l) (s : ℝ) :
    rk (q.vox.leaf x T s) ≤ m.tail * exp (-s) := by
  let := hv.scalar
  exact ((hv.vocal.rankLaw _ _).leaf_le ..).trans (m.leafTail_le _)

private lemma move {z Z : Fin h.g → ℝ} {T U : h.Songs p m l}
    (hzz : ‖z - Z‖ ≤ δ)
    (hc : Caliber x (q.vox.vibe T) (q.vox.vibe U))
    (hg : Gentle x z Z (q.vox.vibe T) (q.vox.vibe U))
    (s : ℝ) :
    gap (q.vox.leaf x T s) (q.vox.leaf x U s) ≤
      fare h m δ l * (m.tail * exp (-s)) := by
  have hp : 0 ≤ m.fee δ l := by cases l; exact H.delta.le; exact le_rfl
  refine leaf_gap hv hc (hzz.trans H.small) hg hp ?_ s
  cases l
  · exact Or.inl hzz
  · exact Or.inr (by simp)


private lemma stall {T : ι → h.Songs p m l}
    {o : Fin h.g → ℝ} (hz : ∀ i, ‖z i - o‖ ≤ W/2)
    (hc : ∀ i j, Caliber x (q.vox.vibe (T i)) (q.vox.vibe (T j)))
    (hg : ∀ i j, Gentle x (z i) (z j) (q.vox.vibe (T i)) (q.vox.vibe (T j)))
    (s : ℝ) :
    ∃ a, rk a ≤ (if l = none then budget h m W δ else 1) * (m.tail * exp (-s)) ∧
      ∀ i, gap (q.vox.leaf x (T i) s) a ≤ fare h m δ l * (m.tail * exp (-s)) := by
  classical
  cases isEmpty_or_nonempty ι
  · refine ⟨⊥, ?_, fun i => isEmptyElim i⟩
    have : 0 ≤ budget h m W δ := zero_le_one.trans (le_max_right ..)
    rw [rk_bot]
    split <;> positivity
  obtain ⟨j⟩ : Nonempty ι := inferInstance
  cases l with
  | some k =>
    simp only [reduceCtorEq, ↓reduceIte, one_mul]
    refine ⟨_, rank_leaf hv (T j) s, fun i => ?_⟩
    have hd : ‖z i - z j‖ ≤ W :=
      (norm_sub_le_norm_sub_add_norm_sub _ o _).trans (by
        rw [norm_sub_rev o]; linarith [hz i, hz j])
    exact leaf_gap hv (hc _ _) (hd.trans H.side) (hg _ _) (le_refl 0) (Or.inr (by simp)) s
  | none =>
    let sample (t : Booths h.g W δ) := Classical.epsilon fun i => ‖z i - o - mid W t‖ ≤ δ/2
    refine ⟨⨆ t, q.vox.leaf x (T (sample t)) s, ?_, fun i => ?_⟩
    · rw [ite_eq_left rfl]
      exact (scanner_rank hv (show Fintype.card (Booths h.g W δ) ≤ capacity h.g W δ from le_rfl)
        (fun t u => hc (sample t) (sample u)) H.side H.tile.le
        (fun t => hz (sample t)) (fun _ _ => hg _ _) s).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · obtain ⟨t, ht⟩ := near H.tile H.delta (hz i)
      have hrep : ‖z (sample t) - o - mid W t‖ ≤ δ/2 :=
        Classical.epsilon_spec (p := fun i => ‖z i - o - mid W t‖ ≤ δ/2) ⟨i,ht⟩
      have hnear : ‖z i - z (sample t)‖ ≤ δ := by
        rw [← sub_sub_sub_cancel_right (z i) (z (sample t)) o]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (mid W t) _).trans ?_
        rw [norm_sub_rev (mid W t)]
        linarith
      exact le_trans (gap_anti_right (le_iSup _ t) _) (move H hv hnear (hc _ _) (hg _ _) s)

omit hv [GenericKit] [VelocityKit] [BT.AptAPI] in
private lemma fare_sub (A : Finset m.Leaf) : ∑ l ∈ A, fare h m δ l ≤ ε :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => fare_nonneg h m H.delta.le _)) H.error

omit hv [GenericKit] [VelocityKit] [BT.AptAPI] in
private lemma fare_le (l : m.Leaf) : fare h m δ l ≤ ε := by
  simpa using fare_sub H {l}

omit H hv [GenericKit] [VelocityKit] [BT.AptAPI] in
private lemma loss (a b p e : ι → ℝ) (s : Finset ι)
    (hb : ∀ i ∈ s, 0 ≤ b i) (ha : ∀ i ∈ s, b i ≤ a i) (hp : ∀ i ∈ s, a i ≤ p i)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hl : ∀ i ∈ s, a i - b i ≤ e i * p i) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ (∑ i ∈ s, e i) * ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hb ha hp he hl
    have h := ih hb.2 ha.2 hp.2 he.2 hl.2
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hb₀ := hb.1
    have hp₀ := hb₀.trans (ha.1.trans hp.1)
    have ha₀ j hj := (hb.2 j hj).trans (ha.2 j hj)
    have hap := Finset.prod_le_prod₀ ha₀ hp.2
    have first := mul_le_mul hl.1 hap (Finset.prod_nonneg ha₀) (mul_nonneg he.1 hp₀)
    have second := mul_le_mul (ha.1.trans hp.1) h
      (sub_nonneg.mpr (Finset.prod_le_prod₀ hb.2 ha.2)) hp₀
    linarith

omit H in
private lemma rank_tuck (a : ∀ l, q.vox.cuts (h.leafLab R x m l)) (t : TrimBits) :
    rk (q.vox.weave.tuck a (t.leaves m)) = ∏ l ∈ t.leaves m, rk (a l) := by
  let := hv.scalar
  exact ((hv.vocal.rankLaw q.choir q.tuner).weave.weave ..).trans
    (Finset.prod_attach _ (fun l => rk (a l)))

private lemma gap_chip (t : TrimBits) (T : ∀ l, h.Songs p m l) (s : ℝ)
    (b : ∀ l, q.vox.cuts (h.leafLab R x m l))
    (hgap : ∀ l ∈ t.leaves m, gap (q.vox.leaf x (T l) (m.fee s l)) (b l) ≤
      fare h m δ l * (m.tail * exp (-(m.fee s l)))) :
    gap (q.vox.chip x t T s) (q.vox.weave.tuck b (t.leaves m)) ≤ ε * t.quota m s := by
  let a l := q.vox.leaf x (T l) (m.fee s l)
  let tuck (A : ∀ l, q.vox.cuts (h.leafLab R x m l)) := q.vox.weave.tuck A (t.leaves m)
  have mono : Monotone tuck := fun _ _ hab => q.rep.fiber.mono _ (fun _ => hab _)
  have meet : tuck (a ⊓ b) ≤ tuck a ⊓ tuck b :=
    le_inf (mono inf_le_left) (mono inf_le_right)
  refine le_trans (sub_le_sub (le_refl (rk (tuck a))) (rk_mono meet)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fare_sub H (t.leaves m)) (by positivity))
  rw [TrimBits.quota_eq, rank_tuck hv a, rank_tuck hv (a ⊓ b)]
  exact loss _ _ _ _ _ (fun _ _ => rk_nonneg _) (fun _ _ => rk_mono inf_le_left)
    (fun _ _ => rank_leaf hv ..) (fun _ _ => fare_nonneg _ _ H.delta.le _) hgap

private theorem marquee : q.vox.Marquee h x m gear ε δ := by
  have hb : 1 ≤ budget h m W δ := le_max_right ..
  have hg (l : m.Leaf) : (if l = none then budget h m W δ else 1) ≤ budget h m W δ :=
    by split <;> [exact le_rfl; exact hb]
  constructor
  · intro _ _ l _ _ hzz hc hm s
    exact (move H hv hzz hc hm s).trans
      (mul_le_mul_of_nonneg_right (fare_le H l) (by positivity))
  · intro t _ _ T U hzz hc hm s
    exact gap_chip H hv t T s _ (fun l hl => move H hv hzz (hc l hl) (hm l hl) _)
  · intro _ ι z l T hs hz hc hm s
    refine house H _ (by positivity) hs hz fun p _ ho => ?_
    obtain ⟨a,ha,hg'⟩ := stall H hv ho (fun i j => hc (p i) (p j)) (fun _ _ => hm _ _) s
    refine ⟨a, ha.trans (mul_le_mul_of_nonneg_right (hg l) (by positivity)), fun i => ?_⟩
    exact (hg' i).trans (mul_le_mul_of_nonneg_right (fare_le H l) (by positivity))
  · intro t _ ι z T hs hz hc hm s
    refine house H _ (by positivity) hs hz fun p _ ho => ?_
    have cover l (hl : l ∈ t.leaves m) :=
      stall H hv ho (fun i j => hc (p i) (p j) l hl) (fun _ _ => hm _ _ l hl) (m.fee s l)
    choose! b hr hgap using cover
    refine ⟨_, ?_, fun i => gap_chip H hv t (T (p i)) s b (fun l hl => hgap l hl i)⟩
    rw [rank_tuck hv]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) hr) ?_
    rw [Finset.prod_mul_distrib, ← TrimBits.quota_eq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Finset.prod_ite_eq']
    split
    · exact le_rfl
    · exact hb

omit H hv in
public theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.marquee {f : Fleet R p}
    (hf : f.Rigorous) : f.Marquee := by
  intro _ _ _ h x ε he
  obtain ⟨δ, hδ, W, hW⟩ := funded h (f.gears h) rfl x he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hW] with m hW
  intro _ _ _ _ _ _ _ _ D hd
  obtain ⟨q,rfl,hq⟩ := hf.represented hd
  exact Mesh.marquee hW hq

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
