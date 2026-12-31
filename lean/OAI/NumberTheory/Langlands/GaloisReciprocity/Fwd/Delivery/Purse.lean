module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emitter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactSamples
public import OAI.NumberTheory.Langlands.Mor.MonicOn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker

/-!
# A purse of affordable levels

Store fee control on every rational fitting box at *all narrower widths*
(where the box fits). Closed under uniform approximation.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

variable {u : ℝ}

/-- Per-tape width-change fee estimate used for the probe. -/
def LiftRate (t : ETape P L) : Prop :=
  ∀ (p) {B : Box L} {u w : ℝ}, B.mass < u → u ≤ w → ∀ {X}, X ≤ box t w B →
    ∀ {c : ℝ}, Paid _ ((t.radTG p u w).push X) c →
      Paid _ X (c + rk X * B.upperDepth p (w-u))

/-- A family with local proxies of low fee at all narrower widths. -/
structure Purse (t : ETape P L) (p : Nat.Primes) (w : ℝ)
    (x : Samples.Family (t.slotScalar w)) : Prop where
  inside {B : Box L} : RatBox B → B.mass < w → x B ≤ box t w B
  pay (ε : ℝ) : 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {B : Box L} {u : ℝ}, RatBox B →
    B.mass < u → u ≤ w → ∃ V ≤ box t u B,
      rdist V ((t.radTG p u w).push (x B)) ≤ ε * B.mass ∧ Paid _ V (C * tariff u B)

lemma push_box (h : t.Valid) (p) (hb : B.mass < u) (hu : u ≤ w) :
    (t.radTG p u w).push (box t w B) = box t u B :=
  (h.slotScalar_projects p (B.mass_pos.trans hb).le hu).push hb.le

lemma rad_monicOn (h : t.Valid) (p) (hb : B.mass < u) (hu : u ≤ w) :
    (t.radTG p u w).MonicOn (box t w B) := by
  rw [Mor.monicOn_iff_rk, push_box h p hb hu, rk_box h hb, rk_box h (hb.trans_le hu)]

lemma tariff_shift (w : ℝ) (B : Box L) (s : ℝ) :
    tariff w (B.shift s) = tariff w B * Real.exp s := by
  simp [tariff, Box.shift, Box.mass, FBand.lower, Real.exp_add]
  ring

lemma Bill.purse {g : Dry t} {l : Wet t} (hg : Bill t U g l) (hp : p ∈ U)
    (inside : ∀ {B : Box L}, B.mass < w → g w B ≤ box t w B)
    (push : ∀ {B : Box L} {u}, B.mass < u → u ≤ w →
      (t.radTG p u w).push (g w B) = g u B) : Purse t p w (g w) where
  inside _ hb := inside hb
  pay ε he := by
    obtain ⟨C,hC,hx⟩ := hg ε he
    refine ⟨C,hC,?_⟩
    intro B u _ hb hu
    obtain ⟨V,hV⟩ := hx hb hp zero_lt_one
    refine ⟨_, hV.inside, ?_, hV.paid⟩
    rw [push hb hu, rdist_comm]
    exact hV.generic

namespace Purse

variable {x y : Samples.Family (t.slotScalar w)} (h : t.Valid)
include h

lemma bot : Purse t p w ⊥ :=
  (bill_bot h).purse (mem_univ p) (fun _ => bot_le) (fun _ _ => Mor.push_bot _)

lemma slot : Purse t p w (box t w) :=
  (bill_box h).purse (mem_univ p) (fun _ => le_rfl) (push_box h p)

lemma combine (hx : Purse t p w x) (hy : Purse t p w y) (k) :
    Purse t p w (fun B => mix k (x B) (y B)) where
  inside hr hb := mix_le k (hx.inside hr hb) (hy.inside hr hb)
  pay ε he := by
    obtain ⟨c,hc,hv⟩ := hx.pay _ (half_pos he)
    obtain ⟨d,hd,hw⟩ := hy.pay _ (half_pos he)
    refine ⟨c+d, add_pos hc hd, ?_⟩
    intro B u hr hb hu
    obtain ⟨V,iv,ev,pv⟩ := hv hr hb hu
    obtain ⟨W,iw,ew,pw⟩ := hw hr hb hu
    rw [add_mul]
    refine ⟨_, mix_le k iv iw, ?_, paid_mix pv pw (h.neutral (B.mass_pos.trans hb).le) k⟩
    let m := t.radTG p u w
    have e : m.push (mix k (x B) (y B)) = mix k (m.push (x B)) (m.push (y B)) := by
      cases k
      · exact (rad_monicOn h p hb hu).push_inf (hx.inside hr (hb.trans_le hu))
          (hy.inside hr (hb.trans_le hu))
      · exact m.push_sup ..
    rw [e]
    refine (rdist_mix_le ..).trans ((add_le_add ev ew).trans ?_)
    rw [← add_mul, add_halves]

lemma closed (ha : ∀ ε : ℝ, 0 < ε → ∃ y, Purse t p w y ∧
    ∀ B : Box L, RatBox B → B.mass < w → rdist (x B) (y B) ≤ ε * B.mass) : Purse t p w x := by
  have hi {B : Box L} (hr : RatBox B) (hb : B.mass < w) : x B ≤ box t w B := by
    apply gap_nonpos.mp
    refine le_of_forall_pos_le_add fun δ hd => ?_
    obtain ⟨y,hy,he⟩ := ha _ (div_pos hd B.mass_pos)
    exact (gap_anti_right (hy.inside hr hb) _).trans ((gap_le_rdist ..).trans
      ((he B hr hb).trans (by rw [div_mul_cancel₀ _ B.mass_pos.ne', zero_add])))
  refine ⟨hi, fun ε he => ?_⟩
  obtain ⟨y,hy,hd⟩ := ha _ (half_pos he)
  obtain ⟨C,hC,hv⟩ := hy.pay _ (half_pos he)
  refine ⟨C,hC,?_⟩
  intro B u hr hb hu
  obtain ⟨V,iv,ev,pv⟩ := hv hr hb hu
  refine ⟨_, iv, ?_, pv⟩
  apply (rdist_triangle _ ((t.radTG p u w).push (y B)) _).trans
  have d := (rad_monicOn h p hb hu).dist_push
    (hy.inside hr (hb.trans_le hu)) (hi hr (hb.trans_le hu))
  simp only [dist_eq_rdist] at d
  rw [d, rdist_comm (y B)]
  refine (add_le_add ev (hd B hr (hb.trans_le hu))).trans ?_
  rw [← add_mul, add_halves]

lemma scalar (hb : B.mass < w) :
    ∃ M, ∀ n : ℤ, Paid _ (box t w (B.shift n)) (M * Real.exp n) := by
  obtain ⟨C,_,hc⟩ := price_box h
  refine ⟨C * tariff w B, fun n => ?_⟩
  rw [mul_assoc, ← tariff_shift]
  exact hc (by simpa [Box.mass, Box.shift] using hb)

lemma uniform (hx : Purse t p w x) (hr : RatBox B) (hb : B.mass < w)
    (ε : ℝ) (he : 0 < ε) :
    ∃ M, ∀ n : ℤ, ∃ V ≤ box t w (B.shift n), rdist V (x (B.shift n)) ≤ ε ∧
      Paid _ V (M * Real.exp n) := by
  obtain ⟨C,_,hc⟩ := hx.pay _ (div_pos he B.mass_pos)
  refine ⟨C * tariff w B, fun n => ?_⟩
  rw [mul_assoc, ← tariff_shift]
  have hV := hc (hr.shift n) (by simpa [Box.mass, Box.shift] using hb) le_rfl
  rw [ETape.radTG, h.radT_self p (B.mass_pos.trans hb).le, Arith.Bundle.map_aid,
    Mor.aid_push, show (B.shift n).mass = B.mass by simp [Box.mass, Box.shift],
    div_mul_cancel₀ _ B.mass_pos.ne'] at hV
  exact hV

/-- Use proxies on a cheap narrow tape to obtain sharper fees here. -/
lemma proxy (hx : Purse t p w x) (hl : LiftRate t) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Box L} {u}, RatBox B → B.mass < u → u ≤ w →
      ∃ V ≤ box t w B, rdist V (x B) ≤ ε * B.mass ∧
        Paid _ V (C * tariff u B + rk V * B.upperDepth p (w-u)) := by
  obtain ⟨C,hC,hv⟩ := hx.pay ε he
  refine ⟨C,hC,?_⟩
  intro B u hr hb hu
  obtain ⟨W,iw,ew,pw⟩ := hv hr hb hu
  let V := box t w B ⊓ (t.radTG p u w).pull W
  have iv : V ≤ box t w B := inf_le_left
  have e : (t.radTG p u w).push V = W := by
    unfold V
    rw [Mor.push_inf_pull, push_box h p hb hu, inf_eq_right.mpr iw]
  refine ⟨V, iv, ?_, hl p hb hu iv (by rwa [e])⟩
  have d := (rad_monicOn h p hb hu).dist_push iv (hx.inside hr (hb.trans_le hu))
  rw [e, dist_eq_rdist, dist_eq_rdist] at d
  exact d ▸ ew

end Purse

/-!
## Rapid probes

Shrink age quadratically in log-band length. Thus also
`age * log(2/band length) → 0`. The purse gives an affordable lattice.
-/

def tail (B : Box L) := B.age * Real.log (2/B.band.len)

structure Rapid (q : Probe L) : Prop extends q.Valid where
  rapid : Tendsto (fun k => tail (q.ref k)) q.outer (𝓝 0)

theorem rapid (hL : 0 < L) (h : L ≤ 0.54) : ∃ q : Probe L, Rapid q := by
  have ex (n : ℕ) : ∃ x : ℚ, 0 < (x:ℝ) ∧ (x:ℝ) < min L (1 / (n+1 : ℝ)) :=
    exists_rat_btwn (by positivity)
  choose x hx hx' using ex
  let q : Probe L := {
    outerU := Ultrafilter.of atTop
    innerU := Ultrafilter.of atTop
    ref := fun n => ⟨⟨0, x n, hx n, by rw [sub_zero]; exact ((hx' n).trans_le (min_le_left ..)).le⟩,
      (x n : ℝ)^2, pow_pos (hx n) _⟩
  }
  have a (k) : (q.ref k).age = (x k : ℝ)^2 := rfl
  have l (k) : (q.ref k).band.len = x k := sub_zero _
  have lim : Tendsto (fun k => (x k : ℝ)) q.outer (𝓝 0) :=
    squeeze_zero (fun k => (hx k).le) (fun k => (hx' k).le.trans (min_le_right ..))
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))

  refine ⟨q, {
    large := Ultrafilter.of_le _
    lo := fun _ => rfl
    narrow := by simpa only [l]
    thin := by simpa only [a, pow_two, mul_zero] using lim.mul lim
    rational := fun k => ⟨⟨0,Rat.cast_zero⟩, ⟨_,rfl⟩, ⟨(x k)^2,Rat.cast_pow ..⟩⟩
    rapid := ?_
  }⟩
  have lim' := lim.mul_const 2
  rw [zero_mul] at lim'
  refine squeeze_zero (fun k => (mul_pos (q.ref k).pos (postage_pos h (q.ref k))).le) ?_ lim'
  intro k
  rw [tail, a, l, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Real.log_le_self (div_pos zero_lt_two (hx k)).le) (hx k).le).trans ?_) (hx k).le
  rw [mul_div_cancel₀ _ (hx k).ne']

namespace Rapid

variable {q : Probe L}

private def narrowWidth (B : Box L) := 2 * B.mass
private def cost (B : Box L) (p : Nat.Primes) (w : ℝ) :=
  (w - narrowWidth B + B.age * logPrime p) * Real.exp B.band.len

private lemma ready (h : Rapid q) (p : Nat.Primes) (hw : 0 < w)
    (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in q.outer, ∀ n,
      let B := q.high (k,n)
      narrowWidth B < w ∧
      C * tariff (narrowWidth B) B ≤ δ * q.beta (k,n) ∧
      B.upperDepth p (w-narrowWidth B) ≤ (w+δ) * Probe.scale (k,n) := by
  have u : Tendsto (fun k => narrowWidth (q.ref k)) q.outer (𝓝 0) := by
    simpa only [narrowWidth, mul_zero] using h.ref_mass.const_mul 2
  have c : Tendsto (fun k => cost (q.ref k) p w) q.outer (𝓝 w) := by
    simpa [cost] using (((tendsto_const_nhds (x := w)).sub u).add
      (h.thin.mul_const (logPrime p))).mul h.narrow.rexp
  have v := (u.add h.rapid).const_mul C
  rw [add_zero, mul_zero] at v
  filter_upwards [u.eventually (gt_mem_nhds hw), c.eventually
    (gt_mem_nhds (lt_add_of_pos_right w hd)), v.eventually (gt_mem_nhds hd)] with k hu hc hv n
  let B := q.high (k,n)
  have m : narrowWidth B = narrowWidth (q.ref k) := congrArg (2 * ·) (q.mass_eq (k,n))
  have a : B.age = (q.ref k).age := rfl
  have l : B.band.len = (q.ref k).band.len := FBand.shift_len ..
  refine ⟨m.trans_lt hu, ?_, ?_⟩
  · rw [tariff, h.lower_high, m, a, l]
    exact le_trans (Eq.le (by unfold Probe.beta tail; ring))
      (mul_le_mul_of_nonneg_right hv.le (q.beta_pos (k,n)).le)
  · have e : B.band.upper = Real.exp B.band.len * B.band.lower := by
      rw [FBand.lower, FBand.len, ← Real.exp_add, sub_add_cancel]; rfl
    rw [Box.upperDepth, e, l, h.lower_high, m, a, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc.le (Probe.scale_pos _).le

private lemma cost_le {m s w x y ε δ a b : ℝ}
    (hm : 0 < m) (hs : 0 < s) (hw : 0 < w) (hd : 0 < δ) (e : δ * (2+w) = ε)
    (hx : 0 ≤ x) (hm' : x ≤ m) (hy : x - y ≤ δ*m)
    (ha : a ≤ δ*(s*m)) (hb : b ≤ (w+δ)*s) :
    a + x*b ≤ (w * (y/m) + ε)*(s*m) := by
  calc
    _ ≤ δ*(s*m) + x*((w+δ)*s) := add_le_add ha (mul_le_mul_of_nonneg_left hb hx)
    _ = δ*(s*m) + x*(w*s) + x*(δ*s) := by ring
    _ ≤ δ*(s*m) + (δ*m + y)*(w*s) + m*(δ*s) := by
      have := sub_le_iff_le_add.mp hy
      gcongr
    _ = _ := by rw [← e]; field_simp; ring

theorem affordable (hq : Rapid q) (h : t.Valid) (hm : t.mult = 1)
    (hl : LiftRate t) (p) (hw : 0 < w) :
    Samples.Affordable (t.slotScalar w) q (Purse t p w) where
  bot := Purse.bot h
  slot := Purse.slot h
  inf hx hy := Purse.combine h hx hy false
  sup hx hy := Purse.combine h hx hy true
  closed := Purse.closed h
  scalar _ hb := Purse.scalar h hb
  uniform hx := Purse.uniform h hx
  efficient {X} hx ε he := by
    let δ := ε / (2+w)
    have hd : 0 < δ := by unfold δ; positivity
    have e : δ * (2+w) = ε := div_mul_cancel₀ _ (by positivity)

    have de : δ ≤ ε := e ▸ le_mul_of_one_le_right hd.le (by linarith)
    obtain ⟨C,_,hc⟩ := hx.proxy h hl _ hd
    filter_upwards [hq.ready p hw C hd] with k hk n
    obtain ⟨hu,ha,hb⟩ := hk n
    let B := q.high (k,n)
    have hm₀ := B.mass_pos
    have fit : B.mass < narrowWidth B := by unfold narrowWidth; linarith
    obtain ⟨V,iv,ev,pv⟩ := hc (hq.rat_high _) fit hu.le
    refine ⟨_, iv, ev.trans (mul_le_mul_of_nonneg_right de hm₀.le), pv.mono ?_⟩
    have mv : rk V ≤ B.mass := by
      have := rk_mono iv
      rwa [rk_box h (fit.trans hu), hm, one_mul] at this
    have rank : (t.slotScalar w).base.rank = w := by simpa [ETape.slotScalar, hm] using h.rank hw.le
    rw [rank]
    exact cost_le hm₀ (Probe.scale_pos _) hw hd e (by
      have := rk_mono (bot_le (a := V)); rwa [Sb.rk_bot] at this) mv
      ((abs_le.mp (abs_rk_sub_le_rdist V (X B))).2.trans ev) ha hb

end Rapid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
