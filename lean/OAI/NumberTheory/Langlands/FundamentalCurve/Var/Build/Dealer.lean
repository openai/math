module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Reservoir


/-!
# Dealing from strong masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {D : Deck t} {ι : Type}

namespace Reservoir
open Trim

variable (p : Reservoir t)
variable {w a b : ℝ} (hw : 0 < w) (lo : 0 ≤ a) (ab : a ≤ b)

include hw lo

private lemma cut (hi : b - p.δ/2 ≤ w) (l : a ≤ w) :
    p.deck.Cuts w (some (a,b)) (w - (stop p.δ a b - a) + p.δ/4) := by
  have u : stop p.δ a b ≤ w := max_le l hi
  have pos : 0 < w - (stop p.δ a b - a) + p.δ/4 := by linarith [p.pos]
  refine .inr ⟨pos, fun x X hx hX ↦ ?_⟩
  let q : MaskJob x.space := ⟨a,b,⊥⟩
  have eq : p.deck.den w x.space X [q] =
      p.deck.screen w x X ⊓ cyl[inr x (p.deck.cell w)] (p.deck.ker w (some (a,b))) := by
    change p.deck.screen w _ _ ⊓ Sb.boxPlus ⊥ _ = _
    rw [p.deck.screen_pack, Sb.bot_boxPlus, insertA_inr]
  rw [← eq, p.den _ _ [q] (by simpa [q] using hi),
    p.v.sect.rk_sections pos.le hX, mul_div_cancel_left₀ _ p.v.mult_pos.ne']
  exact (p.ok hw).upper hx.space hX lo (le_max_left ..) u

include ab

private lemma cost (r : a = 0 ∨ b ≤ w) : p.deck.DealAt p.δ w a b := by
  have d := p.pos
  by_cases h : b - p.δ/2 ≤ w
  · have l : a ≤ w := by rcases r with r|r <;> linarith
    have s : b-p.δ/2 ≤ stop p.δ a b := le_max_right ..
    have u : stop p.δ a b ≤ w := max_le l h
    have val : p.deck.pay w (some (a,b)) =
        w - rk ((p.m w).keep a (stop p.δ a b)) / t.k.mult := by
      rw [Deck.pay, p.kernel h, insertA_inl, Sb.rk_tRight_sub, show len R.G _ = _ from p.zm,
        div_eq_mul_inv]
    have k := abs_le.mp ((p.ok hw).keep_rank (b := stop p.δ a b) lo (le_max_left ..) u)
    refine ⟨?_, by linarith [min_le_right w (b-a)], _, by linarith, p.cut hw lo h l⟩
    rcases le_total a (b-p.δ/2) with e|e
    · linarith [show stop p.δ a b = _ from max_eq_right e]
    · have top : p.deck.ker w (some (a,b)) = ⊤ := by
        rw [p.kernel h, show stop p.δ a b = _ from max_eq_left e,
          (p.ok hw).keep_self, insertA_top]
      rw [Deck.pay, top, Sb.rk_top, show len R.G _ = _ from p.deck.space hw]
      linarith
  · have bot : p.deck.ker w (some (a,b)) = ⊥ := by
      change cyl[_] (p.plain _ _) = _
      rw [plain, ite_eq_right h, insertA_bot]
    refine ⟨?_, ?_, _, le_rfl, Or.inl bot⟩ <;> rw [Deck.pay, bot, Sb.rk_bot]
    · rcases r with r|r <;> linarith
    · linarith [min_le_left w (b-a)]

omit hw lo ab

lemma deal : p.deck.Deal p.δ where
  toClear := p.clear
  pos := p.pos
  nest hw := p.nest hw
  at_ := p.cost
  pressure {w} hw {B} h {X} hX {J} ok := by
    have d := p.pos.le
    rw [p.den (w := w) B X J (fun q hq ↦ by linarith [(ok.1 q hq).2.2.1])]
    refine (abs_sub_le _ _ _).trans ((add_le_add
      ((p.ok hw).estimate h hX (Trim.valid d ok)) (Trim.estimate d J X)).trans ?_)
    rw [List.length_map, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ ((len R.G).nonneg _)
    linarith [mul_nonneg d (Nat.cast_nonneg (α := ℝ) J.length)]

end Reservoir

theorem exists_deal (v : t.Valid) (h : t.HasMasksStrong)
    {δ : ℝ} (hδ : 0 < δ) : ∃ D : Deck t, D.Deal δ := by
  have m (w : ℝ) : ∃ m : Mask t w, 0 < w → m.StrongLaws (δ/4) := by
    by_cases hw : 0 < w
    · obtain ⟨m,g⟩ := h hw.le (show 0 < δ/4 by positivity)
      exact ⟨_, fun _ ↦ g⟩
    exact ⟨⟨R.unit, fun _ _ ↦ ⊤⟩, fun l ↦ (hw l).elim⟩
  choose masks ok using m
  have hpos := v.mult_pos
  have l : 0 ≤ t.k.mult⁻¹ / t.k.mult := by positivity
  let p : Reservoir t := {
    v := v, δ := δ, pos := hδ,
    z := t.leaf _, zn := v.neutral_leaf l
    zm := by rw [Scatter.mass_leaf v l, mul_div_cancel₀ _ hpos.ne']
    m := masks, ok := ok _
  }
  exact ⟨_, p.deal⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
