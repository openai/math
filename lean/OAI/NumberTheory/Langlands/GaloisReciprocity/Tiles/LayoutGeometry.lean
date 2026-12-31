module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Layout
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Layout geometry

Uniformly averaging a shot over the layout source bands is as
good (for total bad-prime bounds) as using one macroscopic source.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse Real
open scoped BigOperators

namespace Band

variable {u b : Band}

theorem Within.refl (b : Band) : b.Within b := ⟨rfl,le_rfl,le_rfl⟩

theorem Within.subset (h : u.Within b) : u.times ⊆ b.times :=
  Set.Ioc_subset_Ioc h.left h.right

theorem Within.dt (h : u.Within b) (hu : u.Good) (hb : b.Good) :
    u.t ≤ b.t + 1/10 := by linarith [h.right, hu.wp, hb.ws]

theorem Within.other (h : u.Within b) (hu : u.Good) (hb : b.Good) (s : Side) :
    u.other s ≤ exp 1 * b.other s := by
  unfold Band.other
  cases s <;> dsimp only
  all_goals
    rw [h.eq_mass, ← mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hb.mp.le
  · linarith [h.dt hu hb]
  · linarith [h.left]

theorem Within.gap {v c : Band} (h : u.Within b) (g : v.Within c)
    (hu : u.Good) (hv : v.Good) (hb : b.Good) (hc : c.Good) (s : Side) :
    |Band.gap s u v - Band.gap s b c| ≤ 1 := by
  cases s <;> unfold Band.gap <;> dsimp only <;>
    rw [abs_le] <;> constructor <;>
      linarith [h.dt hu hb, g.dt hv hc,h.left,g.left]

variable [Scope] [Clock] [Tick]

lemma row_one : (1:ℝ) ≤ Fintype.card Row := by exact_mod_cast Fintype.card_pos

lemma row_pos : (0:ℝ) < Fintype.card Row := one_pos.trans_le row_one

lemma Good.cell (g : b.Good) (i : Row) : (b.cell i).Good :=
  ⟨div_pos g.wp row_pos, (div_le_self g.wp.le row_one).trans g.ws, g.mp⟩

lemma Good.within (g : b.Good) (i : Row) : (b.cell i).Within b := by
  have hp := div_pos g.wp row_pos
  refine ⟨rfl,le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le),?_⟩
  dsimp [Band.cell]
  rw [add_assoc, ← add_one_mul]
  refine add_le_add le_rfl ?_
  have hi : ((rowIdx i).val : ℝ)+1 ≤ Fintype.card Row := by
    exact_mod_cast Nat.succ_le_of_lt (rowIdx i).isLt
  exact (mul_le_mul_of_nonneg_right hi hp.le).trans
    (mul_div_cancel₀ _ row_pos.ne').le

lemma Good.disjoint (g : b.Good) :
    Pairwise fun i j => Disjoint (b.cell i).times (b.cell j).times := by
  have hs {i j} (h : rowIdx i < rowIdx j) :
      Disjoint (b.cell i).times (b.cell j).times := by
    refine Set.disjoint_left.mpr fun z hz hw => (not_lt.mpr (hz.2.trans ?_)) hw.1
    dsimp [Band.cell]
    rw [add_assoc, ← add_one_mul]
    refine add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (div_pos g.wp row_pos).le)
    exact_mod_cast Nat.succ_le_of_lt h
  intro i j e
  exact (rowIdx.injective.ne e).lt_or_gt.elim hs fun t => (hs t).symm

variable {K : Sky}

lemma Good.sum_cell (g : b.Good) (s : Side) (D : District K) (z : K.Z) :
    (∑ i : Row, ((b.cell i).shape D s).thick z) ≤
      Fintype.card Row * (b.shape D s).thick z := by
  classical
  by_cases h : ∀ i, ((b.cell i).shape D s).thick z = 0
  · simp only [h,Finset.sum_const_zero]
    exact mul_nonneg row_pos.le (Profile.nonneg_apply ..)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have him := mem_support hi
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [(g.cell i).thick_of_mem s him, g.thick_of_mem (D := D) s
      ⟨(g.within i).subset him.1,him.2⟩]
    dsimp only [Band.cell]
    rw [div_div_eq_mul_div]; apply le_of_eq; ring
  · intro j _ e
    by_contra ne
    exact Set.disjoint_left.mp (g.disjoint e) (mem_support ne).1 him.1

lemma Good.expect_area (g : b.Good) (s : Side) (D : District K) (X : Shape K) (d : Shot) :
    𝔼 i, d.area ((b.cell i).shape D s) X ≤ d.area (b.shape D s) X := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ row_pos, mul_comm]
  let N : NNReal := ⟨Fintype.card Row,row_pos.le⟩
  unfold Shot.area
  rw [← Shot.contact_sum_left]
  change _ ≤ (N : ℝ) * _
  rw [← Shot.contact_smul_left]
  refine Shot.contact_mono _ ?_ (Filter.Eventually.of_forall fun _ => le_rfl)
  exact Filter.Eventually.of_forall fun z => by
    rw [Profile.sum_apply]
    exact g.sum_cell s D z

end Band

theorem pMass_pos (p : Nat.Primes) : 0 < pMass p := by
  rw [pMass, ← omega_shot .low]
  exact omega_pos _

section
variable (L : Mill)

/-- Normalized edge weight per prime. -/
def weight (s : Side) (b c : Band) (p : Nat.Primes) : ℝ :=
  (shot s p).area (b.shape L.D s) (c.shape L.D s.flip) / (b.m * c.m)

variable {b c : Band}

lemma weight_nonneg (s : Side) (hb : b.Good) (hc : c.Good) (p : Nat.Primes) :
    0 ≤ weight L s b c p :=
  div_nonneg (Shot.area_nonneg ..) (mul_pos hb.mp hc.mp).le

lemma expect_weight [Scope] [Clock] [Tick] (h : L.Works)
    (s : Side) (hb : b.Good) (hc : c.Good) (p : Nat.Primes) :
    𝔼 i, weight L s (b.cell i) c p ≤ 2 * pMass p / b.w := by
  simp only [weight,Band.cell_m,← Finset.expect_div]
  refine le_trans (div_le_div_of_nonneg_right (hb.expect_area ..)
    (mul_pos hb.mp hc.mp).le) ?_
  rw [div_le_iff₀ (mul_pos hb.mp hc.mp), ← Shot.area_flip]
  have h' := h.law.area_le s.flip hc hb (d := (shot s p).flip) rfl
  rw [Side.flip_flip] at h'
  refine le_trans h' ?_
  rw [Band.singleDen,omega_flip,omega_shot]
  calc
    _ ≤ 2 * c.m * b.m * pMass p / b.w := by
      rw [← pMass]
      gcongr
      · exact hb.wp.le
      · exact (pMass_pos p).le
      · exact hb.mp.le
      · exact hc.mp.le
      · exact L.D.le
    _ = _ := by ring

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
