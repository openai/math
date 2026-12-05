module

public import OAI.Yamabe.Surgery.CornerCoordinates
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Module

namespace OAI

/-!
# The fan calculation

The positive quadrants develop once around each complete fan.
-/

namespace Yamabe.Surgery
namespace CornerCoord
public section

theorem continuous_deck : Continuous deck := by unfold deck; fun_prop

@[simp] theorem deck_deck (x : CornerCoord) : deck (deck x) = x := by
  have h : (↑((1:ℝ)/2) : UnitAddCircle) + ↑((1:ℝ)/2) = 0 := by
    rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
  simp [deck, add_assoc, h, -one_div]

theorem deck_ne (x : CornerCoord) : deck x ≠ x := by
  intro e
  have f := congrArg (fun z => z.2.2) e
  have h : (↑((1:ℝ)/2) : UnitAddCircle) = 0 := by simpa [deck] using f
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)] at h
  norm_num at h

@[simp] theorem deck_mem_box (r : ℝ) (x : CornerCoord) :
    deck x ∈ box r ↔ x ∈ box r := by
  simp [box, deck]

theorem isOpen_box (r : ℝ) : IsOpen (box r) :=
  (isOpen_lt (by fun_prop : Continuous (fun x : CornerCoord => |x.1.1|)) continuous_const).inter
  (isOpen_lt (by fun_prop : Continuous (fun x : CornerCoord => |x.2.1|)) continuous_const)
end
end CornerCoord

open CornerCoord

namespace Sector

public theorem continuous_turn (s : Sector) : Continuous s.turn := by unfold turn; fun_prop

namespace Frame

public theorem continuous_act (f : Frame) : Continuous f.act := by unfold act; fun_prop

private def mul (f g : Frame) : Frame :=
  ⟨f.a*g.a+f.b*g.c, f.a*g.b+f.b*g.d, f.c*g.a+f.d*g.c, f.c*g.b+f.d*g.d, f.sign*g.sign⟩

private def one : Frame := ⟨1,0,0,1,1⟩

private theorem act_one (x : CornerCoord) : one.act x = x := by simp [one, act]

private theorem act_mul (f g : Frame) (x : CornerCoord) :
    (f.mul g).act x = f.act (g.act x) := by
  unfold mul act
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only
  · push_cast
    ring
  · module
  · push_cast
    ring
  · module

private theorem mul_adj : ∀ s : Sector,
    s.frame.adj.mul s.frame = one ∧ s.frame.mul s.frame.adj = one := by decide
end Frame
end Sector

open Sector

namespace DevelopedSector
public section

@[simp]
theorem undevelop_develop (p : DevelopedSector) (x : CornerCoord) :
    p.undevelop (p.develop x) = x := by
  unfold undevelop develop
  rw [← Frame.act_mul, (Frame.mul_adj _).1, Frame.act_one]
  cases p <;> first | rfl | exact deck_deck _

@[simp]
theorem develop_undevelop (p : DevelopedSector) (x : CornerCoord) :
    p.develop (p.undevelop x) = x := by
  cases p <;> simp only [develop, undevelop, deck_deck, ← Frame.act_mul,
    (Frame.mul_adj _).2, Frame.act_one]

theorem continuous_develop (p : DevelopedSector) : Continuous p.develop := by
  cases p
  · exact Frame.continuous_act _
  · exact (Frame.continuous_act _).comp continuous_deck
  · exact (Frame.continuous_act _).comp continuous_deck

theorem continuous_undevelop (p : DevelopedSector) : Continuous p.undevelop := by
  cases p
  · exact Frame.continuous_act _
  · exact continuous_deck.comp (Frame.continuous_act _)
  · exact continuous_deck.comp (Frame.continuous_act _)

private theorem develop_onCore {x : CornerCoord} (hx : OnCore x) (p : DevelopedSector) :
    OnCore (p.develop x) := by
  cases p <;> simp [OnCore, develop, Frame.act, deck, hx.1, hx.2]

private theorem undevelop_onCore {x : CornerCoord} (hx : OnCore x) (p : DevelopedSector) :
    OnCore (p.undevelop x) := by
  cases p <;> simp [OnCore, undevelop, Frame.act, deck, hx.1, hx.2]

theorem develop_onCore_iff (p : DevelopedSector) (x : CornerCoord) :
    OnCore (p.develop x) ↔ OnCore x :=
  ⟨fun h => undevelop_develop p x ▸ p.undevelop_onCore h, fun h => p.develop_onCore h⟩

theorem develop_first (k : Fin 5) (x : CornerCoord) : (first k).develop x = x := by
  have h : ∀ k, (Sector.first k).frame = Frame.one := by decide
  change (Sector.first k).frame.act x = x
  rw [h, Frame.act_one]
end

private def last : Sector := (Sector.first 4).next

private def stepFrame (s : Sector) : Frame :=
  ⟨-(s.edge.twist s.cuff), 1, -1, 0, s.edge.sign⟩

private theorem turn_eq (s : Sector) (x : CornerCoord) :
    s.turn x = (let y := (stepFrame s).act x;
      (y.1, (y.2.1, y.2.2 + (↑(s.edge.shift s.cuff) : UnitAddCircle)))) := by
  unfold turn Frame.act stepFrame
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul,
    neg_mul, zero_mul, add_zero, zero_smul, neg_smul, one_smul]
  simp only [Prod.mk.injEq, add_left_inj, true_and]
  exact ⟨⟨by ring, by module⟩, by module⟩

private theorem ordinary (s : Sector) (h : s ≠ last) (x : CornerCoord) :
    s.turn (s.frame.act x) = s.next.frame.act x := by
  have hmat : ∀ s : Sector, s ≠ last →
      (stepFrame s).mul s.frame = s.next.frame ∧ s.edge.shifted s.cuff = false := by decide
  rw [turn_eq, ← Frame.act_mul, (hmat s h).1]
  simp [Seam.shift, (hmat s h).2]

private theorem exceptional (x : CornerCoord) :
    last.turn (last.frame.act x) = deck x := by
  have h : (stepFrame last).mul last.frame = ⟨-1, 0, 0, -1, -1⟩ := by decide
  have he : last.edge.shift last.cuff = 1/2 := by rfl
  rw [turn_eq, ← Frame.act_mul, h, he]
  simp [Frame.act, deck]

public theorem develop_next (p : DevelopedSector) (x : CornerCoord) :
    p.next.develop x = p.sector.turn (p.develop x) := by
  cases p with
  | base s =>
    rw [DevelopedSector.next]
    split
    · rename_i h
      subst s
      exact (develop_first 4 (deck x)).trans (exceptional x).symm
    · rename_i h
      exact (ordinary s h x).symm
  | extra0 =>
    exact (ordinary (Sector.first 4) (by decide) (deck x)).symm
  | extra1 =>
    exact (develop_first 4 x).trans ((exceptional (deck x)).trans (deck_deck x)).symm

public theorem develop_same_sector {p q : DevelopedSector} (hs : p.sector = q.sector) :
    p = q ∨ (p.fan = 4 ∧ ∀ x, p.develop x = q.develop (deck x)) := by
  cases p <;> cases q
  · left; exact congrArg base hs
  · rw [sector_base] at hs; subst_vars
    exact Or.inr ⟨by decide, fun x => congrArg _ (deck_deck x).symm⟩
  · rw [sector_base] at hs; subst_vars
    exact Or.inr ⟨by decide, fun x => congrArg _ (deck_deck x).symm⟩
  · rw [sector_base] at hs; subst_vars
    exact Or.inr ⟨by decide, fun _ => rfl⟩
  · left; rfl
  · exfalso; revert hs; decide
  · rw [sector_base] at hs; subst_vars
    exact Or.inr ⟨by decide, fun _ => rfl⟩
  · exfalso; revert hs; decide
  · left; rfl

public theorem sector_injective {p q : DevelopedSector} (hs : p.sector = q.sector) {x : CornerCoord}
    (h : p.develop x = q.develop x) : p = q := by
  refine (develop_same_sector hs).resolve_right fun hh => deck_ne x ?_
  simpa using congrArg q.undevelop ((hh.2 x).symm.trans h)

private noncomputable def score (x : CornerCoord) : ℝ := x.1.1 + x.2.1

private theorem score_sub (s : Sector) (x : CornerCoord) :
    score x - score (s.turn x) = (↑(s.edge.twist s.cuff)+2) * x.1.1 := by
  simp only [score, turn]
  ring

public theorem exists_quadrant (k : Fin 5) (x : CornerCoord) :
    ∃ p : DevelopedSector, p.fan = k ∧ InQuadrant (p.develop x) := by
  let : Nonempty {p : DevelopedSector // p.fan = k} := ⟨⟨first k, fan_first k⟩⟩
  obtain ⟨⟨p, hp⟩, h⟩ := Finite.exists_max
    (fun z : {p : DevelopedSector // p.fan = k} => score (z.1.develop x))
  have hn := h ⟨p.next, by simpa using hp⟩
  have hb := h ⟨p.prev, by simpa using hp⟩
  have D (s : Sector) : (0 : ℝ) < s.edge.twist s.cuff + 2 := by
    have h : ∀ t : Sector, 0 < t.edge.twist t.cuff + 2 := by decide
    exact_mod_cast h s
  refine ⟨p,hp,?_,?_⟩
  · refine nonneg_of_mul_nonneg_right ?_ (D p.sector)
    rwa [← score_sub, ← develop_next, sub_nonneg]
  · rw [← next_prev p, develop_next]
    change 0 ≤ -(p.prev.develop x).1.1
    refine nonneg_of_mul_nonneg_right ?_ (D p.prev.sector)
    rwa [mul_neg, ← score_sub, ← develop_next, next_prev, neg_sub, sub_nonneg]

private theorem adjacent {x : CornerCoord} {p : DevelopedSector}
    (h : InQuadrant (p.develop x)) (g : InQuadrant (p.next.develop x)) :
    (p.develop x).1.1 = 0 := by
  rw [develop_next] at g
  exact le_antisymm (nonpos_of_neg_nonneg g.2) h.1

private theorem two_step_aux (m n D E : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (ha : 0 ≤ -m - E * (n-D*m))
    (hb : 0 ≤ -(n-D*m)) (h : D ≤ 0 ∨ E ≤ 0) :
    m = 0 ∧ n = 0 := by
  have he : E * (n-D*m) ≥ 0 := by
    rcases h with h|h
    · have hz : n-D*m = 0 := le_antisymm (nonpos_of_neg_nonneg hb)
        (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h hm).trans hn))
      simp [hz]
    · exact mul_nonneg_of_nonpos_of_nonpos h (nonpos_of_neg_nonneg hb)
  have hz : m = 0 := le_antisymm
    (nonpos_of_neg_nonneg (le_trans he (sub_nonneg.mp ha))) hm
  rw [hz, mul_zero, sub_zero] at hb
  exact ⟨hz,le_antisymm (nonpos_of_neg_nonneg hb) hn⟩

private theorem two_step {x : CornerCoord} {p : DevelopedSector}
    (h : InQuadrant (p.develop x))
    (g : InQuadrant (p.next.next.develop x))
    (hn : p.next.next.next ≠ p) : OnCore x := by
  have hsmall : ∀ q : DevelopedSector, q.next.next.next ≠ q →
      q.sector.edge.twist q.sector.cuff ≤ 0 ∨
      q.next.sector.edge.twist q.next.sector.cuff ≤ 0 := by decide
  rw [develop_next, develop_next] at g
  apply (p.develop_onCore_iff x).mp
  exact two_step_aux _ _ (p.sector.edge.twist p.sector.cuff)
    (p.next.sector.edge.twist p.next.sector.cuff) h.1 h.2 g.1 g.2
    (by exact_mod_cast hsmall p hn)

public theorem quadrant_overlap {x : CornerCoord} {p q : DevelopedSector}
    (hf : p.fan = q.fan)
    (h : InQuadrant (p.develop x)) (g : InQuadrant (q.develop x)) :
    p = q ∨ (p.next = q ∧ (p.develop x).1.1 = 0) ∨
    (q.next = p ∧ (q.develop x).1.1 = 0) ∨ OnCore x := by
  by_cases hp : p.next = q
  · subst q; exact .inr (.inl ⟨rfl,adjacent h g⟩)
  by_cases hq : q.next = p
  · subst p; exact .inr (.inr (.inl ⟨rfl,adjacent g h⟩))
  rcases steps p q hf with e|e|e|rfl|rfl
  · exact .inl e
  · cases hp e
  · cases hq e
  · right; right; right; exact two_step h g hq
  · right; right; right; exact two_step g h hp

public section

theorem develop_injective (p : DevelopedSector) : Function.Injective p.develop :=
  (show Function.LeftInverse p.undevelop p.develop from p.undevelop_develop).injective

theorem sector_develop_eq_iff {p q : DevelopedSector} (hs : p.sector = q.sector) (x y : CornerCoord) :
    p.develop x = q.develop y ↔ (p = q ∧ x = y) ∨ (p ≠ q ∧ x = deck y) := by
  by_cases hp : p = q
  · subst q
    simpa using p.develop_injective.eq_iff (a := x) (b := y)
  rw [((develop_same_sector hs.symm).resolve_left (Ne.symm hp)).2 y]
  simpa only [Ne, hp, not_false_eq_true, false_and, true_and, false_or] using
    p.develop_injective.eq_iff (a := x) (b := deck y)

theorem develop_opposite {p : DevelopedSector} (hp : p.fan = 4) (x : CornerCoord) :
    p.opposite.develop x = p.develop (deck x) :=
  ((develop_same_sector p.sector_opposite).resolve_left (p.opposite_ne hp)).2 x

theorem develop_exceptional (x : CornerCoord) :
    (first 4).next.develop x = (x.2, (-x.1.1, -x.1.2)) := by
  change Frame.act ⟨0,1,-1,0,1⟩ x = _
  simp [Frame.act]

theorem develop_extra0 (x : CornerCoord) : extra0.develop x = deck x :=
  develop_first 4 (deck x)

theorem develop_extra1 (x : CornerCoord) :
    extra1.develop x = ((deck x).2, (x.1.1, -x.1.2)) := by
  change (first 4).next.develop (deck x) = _
  simp [develop_exceptional, deck]

theorem develop_mem_box {p : DevelopedSector} (hp : p.fan = 4) {r : ℝ} {x : CornerCoord} :
    p.develop x ∈ box r ↔ x ∈ box r := by
  rcases exceptional_cases p hp with rfl|rfl|rfl|rfl <;>
    simp [develop_first, develop_exceptional, develop_extra0, develop_extra1, deck, box, and_comm]

theorem undevelop_mem_box {p : DevelopedSector} (hp : p.fan = 4) {r : ℝ} {x : CornerCoord} :
    p.undevelop x ∈ box r ↔ x ∈ box r := by
  rw [← develop_mem_box hp, develop_undevelop]

@[simp] theorem develop_base_zero (s : Sector) : (base s).develop 0 = 0 := by
  ext <;> simp [develop, Frame.act]

end
end DevelopedSector
end Yamabe.Surgery

end OAI
