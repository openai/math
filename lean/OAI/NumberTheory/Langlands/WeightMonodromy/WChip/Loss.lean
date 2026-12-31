module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Paint
public import OAI.NumberTheory.Langlands.Well
public import OAI.NumberTheory.Langlands.Ainf.Gauss
import OAI.NumberTheory.Langlands.WeightMonodromy.Chip.CoefficientBox
import OAI.NumberTheory.Langlands.EN.Socket.Scan
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Loss estimates for WChip

We need the regionwise estimate for stripe actions. Assumption:
the label is killed by p^n and its p-torsion has rate 1/n of its rate.
-/

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN MT Analysis.Langlands.Square Filter MeasureTheory
open scoped Ac

public theorem spend_base (p : ℕ) (d : ℝ) (f : Image) (x : Xi) :
    spend .base p d f x = max (f x - d / price p x.2) 0 := by
  rw [spend, fade, radius, Real.exp_neg, price, div_inv_eq_mul, div_inv_eq_mul,
    mul_assoc, mul_comm (Real.log _)]

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
variable {p : ℕ} [hp : Fact p.Prime]
variable {T U : Type} [Finite T] [AddCommGroup T] [PPow p T]
  [Finite U] [AddCommGroup U] [PPow p U]
variable {h : ℝ} {f : Image}

local notation "S" => G.socket
local notation "E" => G.socket.W.eval
local notation "ℓ" => len G.socket.W.D

section

variable {m : Mode} {s : ℝ} (C : WChip G p m s)

public theorem strict (a : T →+ U) (hf : Valid p s h f) :
    (G.socket.castAt h a).push (C.val U h f) =
      C.val T h f ⊓ (G.socket.castAt h a).range := by
  let i := a.range.subtype
  let b := a.rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective
  have hb : Function.Surjective b := a.rangeRestrict_surjective
  have := PPow.of_injective (p := p) i hi
  have h1 : (G.socket.castAt h i).push (C.val U h f) = _ := C.push_val i hi hf
  have h2 : (G.socket.castAt h b).pull (C.val T h f) = _ := C.pull_val b hb hf
  rw [show a = i.comp b from rfl, Socket.castAt_comp, Mor.seq_push, h1, ← h2,
    Mor.push_pull, Mor.range_seq, (G.socket.cast_epic h i hi).range, Mor.push_top]

public theorem actAt_natural (a : T →+ U) (h : ℝ) (z) :
    C.actAt U h z ≫ₐ G.socket.castAt h a = G.socket.castAt h a ≫ₐ C.actAt T h z := by
  unfold Socket.castAt
  rw [actAt_apply, actAt_apply, ← AF.map_seq, ← AF.map_seq, act_natural]

public theorem actAt_natCast (T : Type) [Finite T] [AddCommGroup T] [PPow p T] (h) (n : ℕ) :
    C.actAt T h n = G.socket.castAt h (n • AddMonoidHom.id T) := by
  unfold Socket.castAt
  rw [map_nsmul, Socket.castMap_id, ← Mor.natCast_def, ← AF.endHom_apply,
    map_natCast, map_natCast]

public theorem annihilates {n : ℕ} (hT : ∀ x : T, p^n • x = 0) (h) :
    C.actAt T h (p^n) = 0 := by
  rw [← Nat.cast_pow, actAt_natCast,
    show p^n • AddMonoidHom.id T = 0 from AddMonoidHom.ext hT,
    Socket.castAt, map_zero, AF.map_zero]

end

local notation "O" => unitBall (Tilt p (Cp p))
local notation "τ" => WittVector.teichmuller p

omit [Env] in
public theorem depth_nonneg {x : O} {d} (hx : Depth p x d) : 0 ≤ d :=
  (deep_zero_iff.mpr (show ‖x‖ ≤ 1 from (mem_unitBall _).mp x.2)).le hx.shallow

section

variable {s : ℝ} (C : WChip G p .base s)

/-- Annihilation at high depth. -/
public theorem teich_bot (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
    (hf : Valid p s h f) (x : O)
    (hd : ∀ᵐ y ∂rays, f y ≠ 0 → Deep p x (f y * price p y.2)) :
    (C.actAt T h (τ x)).push (C.val T h f) = ⊥ := by
  by_cases h0 : x = 0
  · subst x; simp
  obtain ⟨d, hx⟩ := exists_depth p h0
  rw [actAt_apply, C.teich _ hf _ hx, ← C.val_zero T h]
  apply C.val_congr _ (hf.spend (depth_nonneg hx)) (valid_zero ..)
  filter_upwards [hd] with y hy
  rw [spend_base, Pi.zero_apply, max_eq_right_iff, sub_nonpos, le_div_iff₀ (price_pos ..)]
  by_cases hfy : f y = 0
  · rw [hfy, zero_mul]; exact depth_nonneg hx
  exact (hy hfy).le hx.shallow

end

variable {e : PosReal} {A : Set Xi}

omit [Env] in
private theorem spend_bound {d : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (hf : Valid p (start p e) h f)
    (hhf : ∀ᵐ y ∂rays, f y = 0 ∨ f y = h) :
    (∫ y, f y ∂rays) - (∫ y, spend .base p d f y ∂rays) ≤
      d / (h * e) * (∫ y, f y ∂rays) := by
  have hg := hf.spend (m := .base) hd
  rw [← integral_sub hf.integrable hg.integrable, ← integral_const_mul]
  apply integral_mono_ae (hf.integrable.sub hg.integrable) (hf.integrable.const_mul _)
  filter_upwards [hhf, hf.band, hg.nonneg] with y hy hyb hyg
  rw [Pi.sub_apply]
  rcases hy with hy|hy
  · rwa [hy, mul_zero, sub_nonpos]
  · have hm := price_mem p (hyb (hy.trans_ne hh.ne'))
    rw [spend_base, hy]
    calc
      _ ≤ h - (h - d / price p y.2) := sub_le_sub_left (le_max_left ..) _
      _ ≤ d / e := by rw [sub_sub_cancel]; exact div_le_div_of_nonneg_left hd e.2 hm.1.le
      _ = _ := by have := e.2; field_simp

variable (C : WChip G p .base (start p e))

private theorem head
    (hh : 0 < h) (hf : Valid p (start p e) h f)
    (hhf : ∀ᵐ y ∂rays, f y = 0 ∨ f y = h)
    (a : U →+ T) (ha : Function.Injective a)
    (hex : ∀ y : T, p • y = 0 ↔ ∃ x, a x = y)
    {x : O} {d} (hx : Depth p x d) :
    (ℓ).sb (C.val T h f) -
        (ℓ).sb ((C.actAt T h p).push (C.val T h f) ⊔ (C.actAt T h (τ x)).push (C.val T h f))
      ≤ d / (h * e) * (ℓ).sb (C.val U h f) := by
  have hv : (G.socket.castAt h a).push (C.val T h f) = _ := C.push_val a ha hf
  rw [Chip.head_length _ _ _ _ (G.socket.castAt h a) (C.actAt U h (τ x)), hv,
    actAt_apply, C.teich _ hf _ hx, C.len_val _ hf,
    C.len_val _ (hf.spend (depth_nonneg hx)), ← mul_sub,
    mul_left_comm (d / _)]
  · have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
    exact mul_le_mul_of_nonneg_left (spend_bound hh (depth_nonneg hx) hf hhf)
      (div_nonneg (rate_nonneg ..) hl.le)
  · rw [actAt_natCast, C.strict _ hf]
    congr 1
    ext y
    rw [Mor.mem_range, Mor.mem_ker]
    exact (G.socket.cast_exact _ _ _ hex y).symm
  · exact C.stable _ hf _
  · rw [← Mor.seq_push, ← Mor.seq_push, C.actAt_natural]

/-- The label is killed at level n; its p-torsion has 1/n of the rate. -/
public structure Laminated (G : Geo finiteKit) (p n : ℕ) (T : Type)
    [Finite T] [AddCommGroup T] : Prop where
  pos : 0 < n
  killed : ∀ x : T, p^n • x = 0
  exists_pker : ∃ (U : Type) (_ : Finite U) (_ : AddCommGroup U) (a : U →+ T),
    Function.Injective a ∧
    (∀ y : T, p • y = 0 ↔ ∃ x, a x = y) ∧
    rate G (.ofFinite U) = rate G (.ofFinite T) / n

public theorem loss {n : ℕ} (hh : 0 < h) (hl : Laminated G p n T)
    {z : AinfC p} {d : ℝ} (hz : Ainf.Low (n / (p * (h * e))) z d)
    (hA : MeasurableSet A) :
    (ℓ).sb (C.region T A h) - (ℓ).sb ((C.actAt T h z).push (C.region T A h)) ≤
      (2 * d / n * p) * (ℓ).sb (C.region T A h) := by
  obtain ⟨U, _, _, a, ha, hex, hr⟩ := hl.exists_pker
  have := PPow.of_injective (p := p) a ha
  have hf := (valid_flat p (start p e) h).indicator hA
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  unfold region
  rw [mul_assoc]
  refine Chip.coefficient_loss _ _ _ hl.pos (mul_pos hp0 (mul_pos hh e.2))
    (le_mul_of_one_le_left ((ℓ).sb_nonneg _) hp1.le)
    (C.stable T hf) (C.annihilates hl.killed h) ?_ ?_ hz
  · intro x hx
    apply C.teich_bot T hf
    filter_upwards [hf.band, hf.top] with y hy hty hny
    apply hx.mono
    rw [mul_left_comm (p : ℝ)]
    rw [max_eq_right hh.le] at hty
    exact mul_le_mul hty (price_mem p (hy hny)).2 (price_pos ..).le hh.le
  · intro x δ hx
    refine (C.head hh hf ?_ a ha hex hx).trans_eq ?_
    · apply Eventually.of_forall
      intro y
      simp only [flat, Set.indicator, max_eq_right hh.le]
      split_ifs <;> simp
    have eq : δ / ((p : ℝ) * (h * e)) * p = δ / (h * e) := by
      rw [mul_comm (p : ℝ), ← div_div, div_mul_cancel₀ _ hp0.ne']
    rw [C.len_val _ hf, C.len_val _ hf, hr, mul_div_assoc (p : ℝ),
      ← mul_assoc (_ / ((p : ℝ) * _)), eq]
    ring

public theorem paint_loss {n : ℕ} (hh : 0 < h) (hl : Laminated G p n T)
    {ι : Type*} [Finite ι] (σ : SimpleFunc Xi ι)
    {z : ι → AinfC p} {d : ℝ} (hz : ∀ i, Ainf.Low (n / (p * (h * e))) (z i) d) :
    let f := (E h).map (C.paint σ T z)
    (ℓ).sb (⊤ : Sb (E h (G.socket.cell T))) - (ℓ).sb f.range ≤
      (2 * d / n * p) * (ℓ).sb (⊤ : Sb (E h (G.socket.cell T))) := by
  intro g
  classical
  let := Fintype.ofFinite ι
  let B := C.stripes T σ
  let u i := C.region T (σ ⁻¹' {i}) h
  have cov : Finset.univ.sup u = ⊤ :=
    top_unique (B.cover h _ fun i => Finset.le_sup (f := u) (Finset.mem_univ i))
  have wt (s : Finset ι) : (ℓ).sb (s.sup u) = ∑ i ∈ s, (ℓ).sb (u i) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      have hd : Disjoint (u i) (s.sup u) :=
        (B.isCompl i h).disjoint.mono_right (Finset.sup_le fun j hj =>
          B.piece_le (ne_of_mem_of_not_mem hj hi) h)
      rw [Finset.sup_insert, Finset.sum_insert hi, ← ih, ← (ℓ).modular,
        hd.eq_bot, (ℓ).sb_bot, add_zero]
  rw [← Mor.push_top, ← cov]

  refine (Chip.loss_sum (ℓ) g Finset.univ u (fun i _ =>
    C.stable_paint T σ ((valid_flat ..).indicator (σ.measurableSet_fiber i)) z)).trans ?_
  rw [wt, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold g u
  rw [C.paint_push T σ z i _ le_rfl]
  exact C.loss hh hl (hz i) (σ.measurableSet_fiber i)

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

/-!
# Stripe tests on a chip
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN MT Analysis.Langlands.Square MeasureTheory
open Arrows.Scene.Windows
open scoped Ac

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
  {p : ℕ} [Fact p.Prime] {s : ℝ}
  (C : WChip G p .base s)
  (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
  {ι : Type*} [Finite ι] (σ : SimpleFunc Xi ι) (h : ℝ)
  (z : ι → AinfC p)

local notation "W" => G.socket.W
local notation "O" => unitBall (Tilt p (Cp p))
local notation "τ" => WittVector.teichmuller p

theorem paint_nil {n : ℕ} (hk : ∀ x : T, p^n • x = 0)
    (hz : ∀ i, ∃ x : O,
      (∀ y : Xi, y.2 ∈ shell p s → σ y = i → Deep p x (h * price p y.2)) ∧
      ∃ a b, z i = τ x * a + p^n * b) :
    ((W).eval h).map (C.paint σ T z) = 0 := by
  let g := ((W).eval h).map (C.paint σ T z)
  suffices h0 : g.push ⊤ ≤ ⊥ by
    have h1 : g.range = ⊥ := by rw [← Mor.push_top]; exact le_bot_iff.mp h0
    apply Mor.ext
    intro x
    have : g x ∈ g.range := ⟨_, rfl⟩
    rw [h1] at this
    rw [Mor.zero_apply]
    simpa only [Sb.mem_bot] using this
  rw [Mor.push_le_iff]
  refine (C.stripes T σ).cover h _ fun i => ?_
  obtain ⟨x, hx, a, b, he⟩ := hz i
  rw [← Mor.push_le_iff]
  unfold g
  rw [C.paint_push T σ z i ((C.stripes T σ).piece i h) le_rfl, ← actAt_apply, he, map_add, map_mul, map_mul,
    C.annihilates hk h, zero_mul, add_zero, Mor.mul_def, Mor.seq_push]
  have hv := (valid_flat p s h).indicator (σ.measurableSet_fiber i)
  refine ((C.actAt T h (τ x)).push_mono (C.stable T hv a)).trans_eq
    (C.teich_bot T hv x (.of_forall fun y hy => ?_))
  simp only [Set.indicator, flat, Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  split_ifs at hy ⊢ with hσ hy'
  · rcases le_total h 0 with hh | hh
    · exact (hy (max_eq_left hh)).elim
    · rw [max_eq_right hh]
      exact hx y hy' hσ
  all_goals contradiction

theorem paint_teich {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ i, ∃ (x : O) (d : ℝ), Depth p x d ∧ z i = τ x ∧
      ∀ y : Xi, y.2 ∈ shell p s → σ y = i →
        a * price p y.2 ≤ d ∧ d ≤ b * price p y.2) :
    let R := (((W).eval h).map (C.paint σ T z)).range
    (W).drop h h b ⊤ ≤ R ∧ R ≤ (W).drop h h a ⊤ := by
  let g := ((W).eval h).map (C.paint σ T z)
  have ha' : Step h h a := ⟨ha, le_add_of_nonneg_right ha⟩
  have hb' : Step h h b := ⟨hb, le_add_of_nonneg_right hb⟩
  have one (i : ι) :
      let u := (C.stripes T σ).piece i h
      (W).drop h h b u ≤ g.push u ∧ g.push u ≤ (W).drop h h a u := by
    obtain ⟨x, d, hd, he, hx⟩ := hz i
    let f := (σ ⁻¹' {i}).indicator (flat p s h)
    have hf : Valid p s h f := (valid_flat ..).indicator (σ.measurableSet_fiber i)
    have h0 : 0 ≤ d := depth_nonneg hd
    have bounds (y : Xi) :
        peel b f y ≤ spend .base p d f y ∧ spend .base p d f y ≤ peel a f y := by
      rw [peel, peel, spend_base]
      by_cases hfy : f y = 0
      · have := div_nonneg h0 (price_pos p y.2).le
        rw [hfy, max_eq_right (sub_nonpos.mpr hb), max_eq_right (sub_nonpos.mpr ha),
          max_eq_right (sub_nonpos.mpr this)]
        exact ⟨le_rfl, le_rfl⟩
      · simp only [f, Set.indicator, flat, Set.mem_preimage, Set.mem_singleton_iff,
          ite_eq_right_iff, not_forall] at hfy
        obtain ⟨lo, hi⟩ := hx y hfy.2.1 hfy.1
        exact ⟨max_le_max (sub_le_sub_left ((div_le_iff₀ (price_pos ..)).mpr hi) _) le_rfl,
          max_le_max (sub_le_sub_left ((le_div_iff₀ (price_pos ..)).mpr lo) _) le_rfl⟩
    change (W).drop h h b (C.val T h f) ≤ g.push (C.val T h f) ∧
      g.push (C.val T h f) ≤ (W).drop h h a (C.val T h f)
    unfold g
    rw [C.paint_push T σ z i (C.val T h f) le_rfl, he, C.teich T hf _ hd,
      C.drop_val T ha' hf, C.drop_val T hb' hf]
    exact ⟨C.val_mono T (hf.peel hb') (hf.spend h0) (.of_forall fun y => (bounds y).1),
      C.val_mono T (hf.spend h0) (hf.peel ha') (.of_forall fun y => (bounds y).2)⟩
  change _ ≤ g.range ∧ g.range ≤ _
  constructor
  · refine ((W).gc_drop_trim hb' _ _).mpr ?_
    exact (C.stripes T σ).cover h _ fun i =>
      ((W).gc_drop_trim hb' _ _).mp ((one i).1.trans (g.push_le_range _))
  · rw [← Mor.push_top, Mor.push_le_iff]
    exact (C.stripes T σ).cover h _ fun i =>
      Mor.push_le_iff.mp ((one i).2.trans (((W).gc_drop_trim ha').monotone_l le_top))

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
