module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Temper
import Mathlib.Algebra.BigOperators.Field

/-!
# Further heat under repricing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Exchange

open Supply Vacuum Kiln Strings Filter
open Mirror (Gear)

variable {I : Type} {U : UFrame I} {T : Tray} {r q : I → RateCard} {B : ℝ} {p : ℕ → ℝ}
  {F : Face} {D : Dial} {A : I → Gear} {b : ∀ i, Book (A i).N Badge} {v : Volume}

variable (h : Exchange U T q r p B) {s : ℕ} {X : Badges}

include h

-- Also used privately in Lander.Temper
lemma tiltSlack (x : (T.shelf F).Unary s X) {δ : ℝ} (d : 0 < δ) (z : ℝ) :
    ∀ᶠ i in U.f, ∀ t : ℝ, 0 < t →
      t*(r i).unit X * (z/p s - δ) ≤ t*(q i).unit X * (z - δ/2/B) := by
  obtain ⟨⟨bb,_⟩,l⟩ := h.par x.sub x.slots
  have ps := (inv_pos.mpr h.cash).trans bb
  have gap : p s * (z/p s - δ) < z - δ/2/B := by
    rw [mul_sub,mul_div_cancel₀ _ ps.ne', sub_lt_sub_iff_left, div_eq_mul_inv (δ/2), mul_comm]
    exact mul_lt_mul_of_pos_of_nonneg' bb (half_le_self d.le) (half_pos d) ps.le
  filter_upwards [(l.mul_const _).eventually (gt_mem_nhds gap)] with i g t tp
  rw [div_mul_eq_mul_div, div_lt_iff₀' ((q i).unit_pos X)] at g
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left g.le tp.le

omit h in
lemma tiltBill {B x y e : ℝ} (p : 0 < B) (q : 0 ≤ x) (g : x ≤ B*y) (he : 0 < e) :
    e/2/B*x ≤ e*y := by
  calc
    _ ≤ e/B*x := by gcongr; exact half_le_self he.le
    _ ≤ e*y := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' p).mpr g) he.le

omit h in
lemma cold_net (L G a t) :
    cold (curve (net p v) s L) G a t = cold (curve v s L) G a t / p s := by
  rw [cold,cold,sub_div,mul_div_assoc]
  rfl

omit h in
lemma hot_net (L G a t w) :
    hot (curve (net p v) s L) G a t w = hot (curve v s L) G a t w / p s := by
  rw [hot,hot,add_div,sub_div,mul_div_assoc,sub_div,sub_div,Finset.sum_div]
  rfl

public theorem bake (z : Oven U (T.shelf F) D q A b v) :
    Oven U (T.shelf F) (temper D h.cash) r A b (net p v) where
  curve_law := by
    intro s L c a t x
    obtain ⟨k,hk,kb,n,l,lw⟩ := z.curve_law x
    have b := (h.par x.base.sub x.base.slots).1.1
    have ps := (inv_pos.mpr h.cash).trans b
    refine ⟨k/p s,by positivity,?_,n,l,fun y yp => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right kb h.cash.le)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ ps h.cash).mpr b.le) hk
    · change curve v s L y / _ = _
      rw [lw _ yp, mul_div_right_comm]
  emit := by
    intro s X j x y l d δ hd
    have pos := h.cash
    filter_upwards [z.emit x y l d (δ/2/B) (by positivity), h.costs x.sub] with i test cost
    intro m u a g H p k
    apply (test m u a g H p k).trans
    rw [mul_comm, mul_comm _ δ]
    exact tiltBill pos ((q i).unit_pos X).le cost.1 hd
  ice := by
    intro s L c a t x δ hd
    have pos := h.cash
    filter_upwards [z.ice x (δ/2/B) (by positivity),
      h.tiltSlack x.base hd (cold (curve v s L) c.G a t)] with i ice s
    intro m u y
    simp only [Chilled,cold_net]
    exact (s _ (A i).c.pos).trans (ice m u y)
  coal := by
    intro s L c a t x j y δ hd
    have pos := h.cash
    filter_upwards [z.coal x j y (δ/2/B) (by positivity),
      h.tiltSlack x.base hd (hot (curve v s L) (c.G.erase j) a t (t.width j))]
        with i coal s
    intro m u y
    rw [Heated,hot_net]
    exact (s _ (A i).c.pos).trans (coal m u y)
  frost := by
    intro R ε μ s L c a t X rp ep np x w ap ar up margin δ hd
    have pos := h.cash
    have e : 0 < ε/2/B := by positivity
    filter_upwards [z.frost rp e np x w ap ar up margin (δ/2/B) (by positivity),
      h.tiltSlack x.base hd (cold (curve v s L) c.G a t), h.costs w.sub, h.costs x.base.sub]
        with i frost f g k
    intro m u y
    obtain ⟨l,z,p,a,H,hH,ice,test⟩ := frost m u y
    refine ⟨l,z,p,a,H,hH,?_,?_⟩
    · simp only [Chilled,cold_net]
      exact (f z p).trans ice
    intro E hr P sl small R₁ r₁ W w₁ V v₁ block
    have test' := test E hr P sl
    have p₁ := D.tol_pos _ _ _ rp e np
    apply le_trans (test' (le_trans small ?_) R₁ r₁ W w₁ V v₁ block)
    · gcongr 2
      exact tiltBill pos ((q i).unit_pos X).le g.1 ep
    change z*(r i).unit c.A*(D.tol R (ε/2/B) μ / B) ≤ _
    rw [mul_assoc,mul_assoc,← mul_div_assoc,mul_div_right_comm]
    gcongr
    exact (div_le_iff₀' pos).mpr k.2

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Exchange
