module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Gated tests on slits
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep
open scoped Ac

namespace Bulb
variable {A C : Ac.{0}} [Tensor A] {sat : A} (p : Bulb sat)

abbrev arc (T : ActionA C A) (v : C) :
    Mor (T v p.lamp) (T (T v sat) p.dress) :=
  T.map (aid v) p.eta ≫ₐ (T.assoc ..).inv

theorem beam_arc (T : ActionA C A) {x v z : C}
    (i : Mor x v) (g : Mor (T v sat) z) :
    p.beam T i g =
    (T.right p.lamp).map i ≫ₐ p.arc T v ≫ₐ (T.right p.dress).map g := by
  have e : T.map i p.eta = (T.right p.lamp).map i ≫ₐ T.map (aid _) p.eta := by
    change _ = T.map i (aid _) ≫ₐ _
    rw [← BiAF.map_seq,Mor.seq_aid,Mor.aid_seq]
  rw [beam,e,arc,Mor.seq_assoc,Mor.seq_assoc]
  rfl

variable [Abel C] [Measured C] (T : ActionA C A) {x v z : C}

/-- Relative image size through a slit into the target quotient. -/
def Flame (δ : ℝ) (J : Sb v) (K : Sb (T v sat)) : Prop :=
  (1-δ) * rk ((T.right p.lamp).sub J) ≤
    gap ((p.arc T v).push ((T.right p.lamp).sub J)) ((T.right p.dress).sub K)


theorem sight_iff {i : Mor x v} {g : Mor (T v sat) z}
    (m : i.Monic) (e : ∀ b, (T.right b).Exact) (δ : ℝ) :
    Sight δ (p.beam T i g) ↔ p.Flame T δ i.range g.ker := by
  unfold Flame
  rw [(e _).sub_range,(e _).sub_ker,← Mor.pull_bot,← Mor.gap_gc,
    ← Mor.range_seq,← Mor.range_seq,Mor.seq_assoc,← p.beam_arc,
    gap,inf_bot_eq,Sb.rk_bot,sub_zero]
  have l := (len C).rk_monic ((e p.lamp).map_monic m)
  change rk ((T.right p.lamp).map i).range = len C (T x p.lamp) at l
  rw [l]
  unfold Sight
  have k := (len C).ker_add_rk (p.beam T i g)
  change _ + rk (p.beam T i g).range = _ at k
  constructor <;> intro <;> linarith


/-- Extend visible through coupons if the effective kernel is contained
in coupon kernels up to arbitrarily small gap. -/
theorem flame_approx {δ s : ℝ} (e : (T.right p.dress).Scales s)
    {J : Sb v} {K : Sb (T v sat)}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ K', gap K K' ≤ ε ∧ p.Flame T δ J K') :
    p.Flame T δ J K := by
  apply le_of_forall_pos_le_add
  intro ε pos
  have s1 : 0 < s+1 := by linarith [e.nonneg]
  obtain ⟨L,l,f⟩ := h (ε/(s+1)) (div_pos pos s1)
  refine le_trans f ((gap_triangle _ ((T.right p.dress).sub K) _).trans
    (add_le_add le_rfl ?_))
  have g : s * gap K L ≤ ε := by nlinarith [(le_div_iff₀ s1).mp l,gap_nonneg K L]
  refine Eq.trans_le ?_ g
  rw [gap,← e.exact.sub_inf,Sb.rk_eq,Sb.rk_eq,e.sb_mul,e.sb_mul,gap,Sb.rk_eq,Sb.rk_eq,mul_sub]


omit [Measured C] in
theorem arc_natural (f : Mor v x) :
    p.arc T v ≫ₐ (T.right p.dress).map ((T.right sat).map f) =
      (T.right p.lamp).map f ≫ₐ p.arc T x := by
  have n := T.assoc_nat f (aid sat) (aid p.dress)
  simp at n
  change _ ≫ₐ T.map (T.map f (aid _)) (aid _) = T.map f (aid _) ≫ₐ _
  apply (T.assoc x sat p.dress).hom_monic.cancel.mp
  unfold arc
  simp only [Mor.seq_assoc,n,IsoA.inv_hom_seq,IsoA.inv_hom,Mor.seq_aid]
  simp [← BiAF.map_seq]

variable {p T} in
theorem Flame.back {δ : ℝ} {J : Sb v} {L : Sb x} {K : Sb (T v sat)} {M : Sb (T x sat)}
    (h : p.Flame T δ L M)
    {f : Mor v x} (m : f.Monic)
    (e : ∀ b, (T.right b).Exact) (j : f.push J = L)
    (k : ((T.right sat).map f).pull M = K) :
    p.Flame T δ J K := by
  unfold Flame at *
  rw [← j,(e _).sub_push,← Mor.seq_push,← p.arc_natural,Mor.seq_push,Mor.gap_gc,
    ← (e _).sub_pull,k] at h
  suffices ∀ S, rk (((T.right p.lamp).map f).push S) = rk S by rwa [this] at h
  intro S
  have g := ((T.right p.lamp).map f).gap_gc S ⊥
  rwa [Mor.pull_bot,((e _).map_monic m).ker,gap,gap,inf_bot_eq,inf_bot_eq,
    Sb.rk_bot,Sb.rk_bot,sub_zero,sub_zero] at g

end Bulb
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
