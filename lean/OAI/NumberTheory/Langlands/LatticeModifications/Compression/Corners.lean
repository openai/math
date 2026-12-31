module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Placement
import OAI.NumberTheory.Langlands.FinLaw.Pi
import OAI.NumberTheory.Langlands.FinLaw.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scaled
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Panel

/-!
# Bin corners on an isotropic backdrop
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

variable {σ : ℝ}

namespace PatchKit

/-- Isotropic detector regime for the patch kit. -/
structure Round (p : PatchKit ι B M) (σ : ℝ) : Prop where
  scale : p.σ = fun _ => σ
  pos : 0 < σ
  width : σ ≤ p.b.ε * p.R

lemma Round.norm (h : p.Round σ) (x) :
    ‖scaled p.σ x‖ = ‖x‖ / σ := by rw [h.scale, scaled_const h.pos]

lemma Round.small (h : p.Round σ) : σ ≤ p.R / 4 := by
  apply h.width.trans
  have e : p.b.ε ≤ 1 / 4 := by
    have := p.fits.small
    rw [← p.b.δ_four]; exact (pow_le_pow_left₀ p.b.δ_pos.le this 4).trans (by norm_num)
  nlinarith [p.msg.pos]

variable (p)

abbrev point (k : p.box.Noise) := p.box.point p.σ k
abbrev node (k : p.box.Noise) : G ι B := p.box.node p.σ k

def corner (j : p.box.Bin) : p.box.Noise := p.box.split.symm (j, 0)

lemma bin_corner (j) : p.box.bin (p.corner j) = j :=
  congrArg Prod.fst (p.box.split.apply_symm_apply _)

lemma point_corner (j) (i : ι) :
    p.point (p.corner j) i = (j i).val * p.σ i := by
  have slot : p.box.slot (p.corner j) = 0 :=
    congrArg Prod.snd (p.box.split.apply_symm_apply _)
  have h := (p.box i).point_split (p.σ i) (p.corner j i)
  change p.point (p.corner j) i = (p.box.bin (p.corner j) i).val * _ +
    (p.box.slot (p.corner j) i).val * _ at h
  simpa [p.bin_corner, slot] using h

lemma between (k : p.box.Noise) (i) :
    p.point k i - p.point (p.corner (p.box.bin k)) i ∈ Set.Ico 0 (p.σ i) := by
  rw [point_corner]
  have e : snap (p.σ i) (p.point k i) = _ := (p.box i).snap_point (p.pos i) (k i)
  change _ = (p.box.bin k i).val * p.σ i at e
  rw [← e]
  exact sub_snap (p.pos i) _

/-- Off the first bin. -/
def ClearOfEdge (k : p.box.Noise) := ∀ i, p.box.bin k i ≠ 0

lemma shifted_between (k n : p.box.Noise) (hk : p.ClearOfEdge k) (i) :
    p.point k i - p.point (p.corner (p.box.bin (k - n)) + n) i
      ∈ Set.Ico 0 (p.σ i) := by
  have big : p.σ i ≤ p.point k i := by
    have h := (p.between k i).1
    rw [p.point_corner] at h
    have gt : (1 : ℝ) ≤ (p.box.bin k i).val := by
      exact_mod_cast Nat.pos_of_ne_zero (fun e => hk i (Fin.ext e))
    nlinarith [p.pos i]
  let K := p.corner (p.box.bin (k - n))
  let d := p.point (k - n) i - p.point K i
  have hd : d ∈ Set.Ico 0 (p.σ i) := p.between (k - n) i
  suffices eq : p.point k i - d = p.point (K + n) i by
    show p.point k i - p.point (K + n) i ∈ _
    rwa [← eq, sub_sub_cancel]
  have inside v : p.point v i ∈ Set.Ico 0 ((p.box.side p.σ) i) :=
    p.box.point_inside p.pos v i
  refine tick_unique ?_ ⟨by linarith [hd.2], by linarith [hd.1, (inside k).2]⟩
    (inside _)
  have add (a b) : p.point (a + b) i - (p.point a i + p.point b i) ∈
      ticks ((p.box.side p.σ) i) := (p.box.point_add p.σ a b).mem i
  have s := add (k - n) n
  rw [sub_add_cancel] at s
  convert sub_mem s (add K n) using 1
  dsimp [d]
  abel

lemma corner_mesh (j : p.box.Bin) (n) :
    p.node (p.corner j + n) - p.node n ∈ grid p.σ B := by
  have hc : p.node (p.corner j) ∈ grid p.σ B := by
    refine mem_grid_iff.mpr ?_
    change ∀ i, p.point (p.corner j) i ∈ _
    intro i; rw [p.point_corner]; exact nat_mul_tick ..
  have h : p.node (p.corner j + n) - (p.node (p.corner j) + p.node n) ∈ grid p.σ B :=
    grid_le (p.box.side_mem p.σ) (p.box.node_cong p.σ (p.corner j) n).mem
  convert add_mem h hc using 1
  abel

open FinLaw

def zeroBin (i : ι) : (p.box i).Bin → ℝ := Set.indicator {0} (fun _ => 1)
def edgeRisk (k : p.box.Noise) := ∑ i, p.zeroBin i (p.box.bin k i)

lemma zeroBin_pos (i) (x) : 0 ≤ p.zeroBin i x :=
  by unfold zeroBin; apply Set.indicator_nonneg; intros; exact zero_le_one

lemma edge_pos (k) : 0 ≤ p.edgeRisk k := Finset.sum_nonneg fun _ _ => p.zeroBin_pos ..

lemma clear {k} (h : p.edgeRisk k < 1) : p.ClearOfEdge k := by
  intro i eq
  have le : p.zeroBin i (p.box.bin k i) ≤ p.edgeRisk k :=
    Finset.single_le_sum (f := fun j => p.zeroBin j (p.box.bin k j))
      (fun _ _ => p.zeroBin_pos ..) (Finset.mem_univ i)
  rw [eq, zeroBin, Set.indicator_of_mem (Set.mem_singleton _)] at le
  linarith

lemma edge_spec :
    (unif _).expect p.edgeRisk ≤ p.b.L * p.b.δ := by
  have eq :
      (unif _).expect p.edgeRisk =
      (unif p.box.Bin).expect (fun j => ∑ i, p.zeroBin i (j i)) := by
    rw [← map_unif_fst (α := p.box.Bin) (β := p.box.Depth), ← map_unif_equiv p.box.split,
      expect_map, expect_map]
    rfl
  rw [eq, expect_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.dim p.b.δ_pos.le)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  change (unif ((i : ι) → (p.box i).Bin)).expect _ ≤ _
  rw [unif_pi, expect_eval_pi]
  change (unif (p.box i).Bin).prob {0} ≤ _
  rw [prob_singleton, unif_apply]
  change (Nat.card (Fin _) : ℝ)⁻¹ ≤ _
  rw [Nat.card_fin, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact (p.good i).1

end PatchKit

namespace Backdrop

variable (a : Backdrop p D) (h : p.Round σ)

include h
lemma upper (x : G ι B) : ‖(a.A' x).1‖ ≤ 2 * ‖x.1‖ := by
  change ‖a.A x.1‖ ≤ _
  have k := a.near.upper x.1
  rw [h.norm, h.norm, ← mul_div_assoc, div_le_div_iff_of_pos_right h.pos] at k
  exact k.trans (mul_le_mul_of_nonneg_right (by linarith [p.fits.small]) (norm_nonneg _))

lemma lower (x : G ι B) : ‖x.1‖ ≤ 2 * ‖(a.A' x).1‖ := by
  change _ ≤ 2 * ‖a.A x.1‖
  have k := a.near.lower x.1
  rw [h.norm, h.norm, ← mul_div_assoc, div_le_div_iff_of_pos_right h.pos] at k
  nlinarith [p.fits.small, norm_nonneg x.1]

lemma upper_inv (x : G ι B) : ‖(a.A'.symm x).1‖ ≤ 2 * ‖x.1‖ := by
  simpa using a.lower h (a.A'.symm x)

end Backdrop

lemma PatchKit.Round.point {k k' : p.box.Noise} (h : p.Round σ)
    (le : ∀ i, p.point k i - p.point k' i ∈ Set.Ico 0 (p.σ i)) :
    ‖(p.node k - p.node k').1‖ ≤ σ := by
  rw [pi_norm_le_iff_of_nonneg h.pos.le]
  intro i
  change |p.point k i - p.point k' i| ≤ _
  rw [abs_of_nonneg (le i).1]
  exact (le i).2.le.trans (by rw [h.scale])

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
