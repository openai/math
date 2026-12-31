module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Gap
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobility
import OAI.NumberTheory.Langlands.ScoreCAT

import OAI.NumberTheory.Langlands.PagesBasic

import OAI.NumberTheory.Langlands.RelA.Rank

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PanelAction
public import OAI.NumberTheory.Langlands.Layout.Supported
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Paint
import OAI.NumberTheory.Langlands.Panel.PanelBasic

/-!
# Testability of an equivariant layout

Each site occurs as a block of a represented layout.
The page for that block varies equivariantly in the site's shift parameter.
Therefore (clipped) layout scores are Mobile. This passes via the packing
relation and its small defect; in particular we cannot spend defect per block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open RankMotion Panel Corner
open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable (P : Panel Ω C D) {X Y : C}

omit [LengthComplete C] [LengthComplete D] [Finite Ω] [Nonempty Ω] in
private lemma patch (R : RelA X Y) {a b} (h : b ≤ R.push a)
    (z : BookPoint Ω) (t : ℝ) :
    P.slice Y z t ⊓ P.J.sub b ≤
      (P.J.relMap R).push (P.J.sub a ⊓ P.slice X z t) := by
  obtain ⟨ι, _, p, v, rfl⟩ := z.exists_page
  have proj (Y : C) (u : Sb Y) : P.slice Y (p.point v) t ⊓ P.J.sub u =
      ((P.proj p v t).app Y).push (P.J.sub u) := by
    rw [AF.sub, ← P.push_slice, P.slice_point, ← Mor.range_seq, ← Mor.range_seq,
      (P.proj ..).natural]
  rw [proj, inf_comm, proj]
  have le : P.J.sub b ≤ (P.J.relMap R).push (P.J.sub a) := by
    rw [← P.exactJ.sub_rel_push]; exact P.J.sub_mono h
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rel⟩ := le hy
  exact ⟨_, ⟨_, hx, rfl⟩, (P.proj ..).relMap_maps R rel⟩

variable [EvalAPI] {κ : Type} [Finite κ]

lemma dist_patch (mirror : Mirrors P) {L : Layout X κ} {v}
    (h : L.Represents v) (x : κ → BookPoint Ω) (t : ℝ) :
    dist ((P.eval L x).ge t) (⨆ i, P.slice X (x i) t ⊓ P.J.sub (v i)) ≤
      18 * L.defect (len C) := by
  let R := P.J.relMap L.pack
  let a := (P.mix L.split x).ge t
  let b := ⨆ i, P.slice X (x i) t ⊓ P.J.sub (v i)
  have ha : b ≤ R.push a := by
    unfold a
    rw [P.evalSpec.mix_ge]
    exact iSup_le fun i => (patch P L.pack (h.le i) (x i) t).trans
      (R.push_mono (le_iSup (fun i => P.J.sub (L.split.block i) ⊓ P.slice L.obj (x i) t) i))
  have hb : R.push a ≤ R.push (R.flip.push b) := by
    apply R.push_mono
    unfold a R
    rw [P.evalSpec.mix_ge, ← AF.relMap_flip]
    refine iSup_le fun i => ?_
    rw [inf_comm]
    refine (patch P L.pack.flip (h.supported i) (x i) t).trans (RelA.push_mono _ ?_)
    rw [inf_comm]
    exact le_iSup (fun i => P.slice X (x i) t ⊓ P.J.sub (v i)) i
  have err := R.flip.dist_push_push b
  have sc : P.J.Scales 1 := AF.scales_one_iff.mpr ⟨P.exactJ, P.len_J⟩
  unfold R at err
  rw [RelA.defect_flip, RelA.flip_flip, sc.defect_eq, dist_comm] at err
  rw [dist_comm, show (18:ℝ) = 1+17 by norm_num, add_mul, one_mul]
  refine (dist_triangle b (R.push a) _).trans
    (add_le_add (le_trans ?_ err) ((mirror L x).fwd t))
  rw [dist_eq_rdist, dist_eq_rdist, rdist_of_le ha, rdist_of_le (ha.trans hb)]
  exact sub_le_sub (rk_mono hb) le_rfl

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
/-- Score table clipped at B, across a represented layout. -/
lemma mobile [Fintype I] [Add G] (mirror : Mirrors P)
    {L : Layout X κ} {v : I → Sb X} {η B : ℝ} {σ : G → Equiv.Perm Ω}
    (f : κ ↪ I)
    (h : L.Represents (v ∘ f)) (small : 18 * L.defect (len C) ≤ η) (hB : 0 ≤ B)
    (x : κ → G → BookPoint Ω)
    (shift : ∀ h i g, (x i g).comap (σ h) = x i (g + h)) :
    Mobile (panelAction P X σ) v η B 0
      (fun s => (shade B (P.eval L (fun i => x i (s (f i))))).1) := by
  classical
  cases nonempty_fintype κ
  refine .leaf (fun s => shade_band hB _) (fun t => ?_)
  simp only [shade, send, RelA.ge_pushScore, RelA.refl_push]
  split
  · left; exact fun _ => rfl
  split
  · let z := Function.extend f x (fun _ _ => BookPoint.const 0)
    have ez (i) : z (f i) = x i := Function.Injective.extend_apply f.injective ..
    refine Readable.patches P X (Finset.univ.map f) z ?_ t (fun s => ?_)
    · intro h i hi g
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      rw [ez]; exact shift ..
    rw [Finset.sup_map]
    simp only [Function.comp_def, ez, Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos]
    exact (dist_patch P mirror h ..).trans (small.trans (le_abs_self η))
  · right; left; exact fun _ => rfl

omit [EvalAPI]
variable {I G ι : Type} [Fintype I] [Add G] {Y : D} {η B : ℝ}
  {v : I → Sb X} {A : Action (Sb X) G Y}

omit [LengthComplete C] in
private lemma pack {z : (I → G) → ι → Corner.Flag Y}
    (h : ∀ i, Mobile A v η B 0 (fun s => (z s i).1))
    (l : List ι) (hl : l ≠ []) :
    Mobile A v η B l.length (fun s => (pile (z s) l).1) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : l = []
    · subst l; simpa [pile] using (h i).succ
    simp only [List.length_cons, pile_cons, Score2.coneAdd_eq]
    exact Mobile.add ((h i).mono (Nat.zero_le _)) (ih e)

private lemma pile_clip {H : ℝ} (hb : 0 < B) (z : ι → Corner.Flag Y)
    (thin : ∀ i, (z i).Thin H) (l : List ι) :
    |dist (pile z l) 0 - dist (pile (shade B ∘ z) l) 0| ≤ l.length * (H^2/B) := by
  apply (abs_dist_sub_le ..).trans
  induction l with
  | nil => simp [pile_nil]
  | cons i l ih =>
    rw [pile_cons, pile_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1,
      add_mul, one_mul]
    exact (dist_coneAdd_le ..).trans (add_le_add (shade_small hb (thin i)) ih)

omit [LengthComplete C] in
theorem sample_pile (l : List ι) (hl : l ≠ []) (hb : 0 < B)
    {δ ε H : ℝ} (he : 0 < ε) (small : |η| ≤ δ)
    (acc : PairAccuracy B l.length (ε ^ 2) δ)
    (norm : len D Y = 1)
    {μ ν : FinLaw (I → G)} {t}
    (close : Close t v μ ν) (ht : t ≤ δ)
    (z : (I → G) → ι → Corner.Flag Y) (scale : A.amp.scale = 1)
    (h : ∀ i, Mobile A v η B 0 (fun s => (shade B (z s i)).1))
    (thin : ∀ s i, (z s i).Thin H) :
    ∃ s ∈ μ.support, ∃ r ∈ ν.support, dist (pile (z s) l) 0 ≤ dist (pile (z r) l) 0 +
      (ε + 2 * l.length * (H^2/B)) := by
  let w s := shade B ∘ z s
  let f s := (pile (w s) l).1.pair (pile (w s) l).1
  have test := pack (z := w) h l hl
  have le : μ.expect f - ν.expect f ≤ ε ^ 2 := by
    have t := acc scale close ht (by rw [norm, mul_one]; exact small) test test
    rw [norm, mul_one] at t
    exact (abs_le.mp t).2
  obtain ⟨s, hs, lo⟩ := μ.support.exists_min_image f μ.support_nonempty
  obtain ⟨r, hr, hi⟩ := ν.support.exists_max_image f ν.support_nonempty
  have dist_le : dist (pile (w s) l) 0 ≤ dist (pile (w r) l) 0 + ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq, ← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq]
    have he' : 0 ≤ 2 * dist (pile (w r) l) 0 * ε := by positivity
    change f s ≤ f r + _ + _
    linear_combination le + μ.le_expect lo + ν.expect_le hi + he'
  refine ⟨s, hs, r, hr, ?_⟩
  unfold w at dist_le
  linear_combination dist_le +
    (abs_le.mp (pile_clip hb _ (thin s) l)).2 +
    (abs_le.mp (pile_clip hb _ (thin r) l)).1

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
