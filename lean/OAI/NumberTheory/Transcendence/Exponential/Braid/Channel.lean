module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Run
import OAI.NumberTheory.Transcendence.Exponential.Braid.Slip
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# The masked channel

Transmit a label I at o to t, also making its front read available at a
and back read at b. Slot known at o, r, b. The trick (cf. P4 §§13–14)
is that r serves to restore some masked values from the front read,
while slightly discounting their controllers relative to an actual read at b.

This file develops and prices this channel via Bill. As ingredients we use
polygon sharing and the sliding-digit limit from the Slip file.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Tensor
open scoped Classical

variable {X : Type} {V : View X} {F : X → ℂ} {p : ℝ}

namespace Bill

open Filter Topology in
theorem limit {G : ℝ → X → ℂ} (ht : ∀ x, Tendsto (fun t => G t x) atTop (𝓝 (F x)))
    (h : ∀ t, Bill V (G t) p) : Bill V F p := by
  constructor
  intro Y _ L H k r hk hr
  exact (isClosed_tp L _).mem_of_tendsto
    (f := fun t y => H y * G t (k y)) (b := atTop)
    (tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.mul (ht (k y)))
    (Eventually.of_forall fun t => (h t).bound hk hr)

/-- Broadcast a known value to a set of sites at width cost
times size in nats. -/
theorem broadcast {T : Set Plane} (hT : T.Finite) {w : ℝ} (hw : Width T w)
    {Y : Type} [Finite Y] {f : X → Y}
    {s : Plane} (hf : V.Has s f) (hs : s ∈ T)
    (k : ∀ W : View X, W.More V → (∀ t ∈ T, W.Has t f) → Bill W F p) :
    Bill V F (w * logCard Y + p) := by
  let := hT.fintype
  let site : Option T → Plane := fun o => Option.elim o s Subtype.val
  let tuple (z : X × (T → Y)) : Option T → Y := fun o => Option.elim o (f z.1) z.2
  refine tell (Layout.shared Subtype.val Y) (fun x (_ : T) => f x) ?_
    (k _ (V.plus_more ..) (fun t h _ _ _ _ e => e.2 ⟨t, h⟩ rfl))
  have hb : Bill (View.original (Layout.shared site Y)) (shared _ _ _) (w * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact hw.tp site (by rintro (_|t); exact hs; exact t.2) Y
  refine (hb.pull tuple (fun _ _ => trivial) ?_).congr ?_
  · rintro _ x y hx hy e (_|t) rfl
    · exact hf hx hy e.1
    · exact e.2 t rfl
  · intro z _
    simp [shared, tuple, Option.forall, funext_iff]
    grind

end Bill

theorem Bill.duo {A B C : Type} [Finite A] [Finite B]
    {s t u : Plane} {x : X → A} {y : X → B} {z : X → C}
    (hx : V.Has s x) (hy : V.Has t y) (hz : V.Has u z)
    (K : C → A → B → ℂ) :
    Bill V (fun q => K (z q) (x q) (y q))
      (dist s u * logCard A + dist t u * logCard B) := by
  exact send hx u fun _ i hx' =>
    kernel (hy.more i) ((hz.more i).pair hx') (fun y zx => K zx.1 zx.2 y)

variable {n : ℕ}

namespace Slip

/-! ## Two-digit route -/

variable [NeZero n]

private def fee (u : Slip n) (o a r t : Plane) :=
  (dist o a + dist a r + dist r t) * logCard u.Front + dist o t * logCard u.Chord

variable {o a r t : Plane}

private theorem single (u : Slip n) {x y w z m : X → Digit n}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (fee u o a r t) := by
  refine Bill.limit (fun q => u.protocol ..) ?_
  intro b
  have ho := hx.pair hmo
  have hr := hy.pair hmr
  have hb := (Bill.of_has (ho.map (Function.uncurry (u.kernelO b)))).mul_has
    (hr.map (Function.uncurry (u.kernelR b)))
  have h₁ := Bill.duo (ho.map (Function.uncurry u.oa)) (hr.map (Function.uncurry u.ra))
    hw (u.kernelA b)
  have h₂ := Bill.duo (hx.map u.v) (hr.map (Function.uncurry u.rt)) hz (u.kernelT b)
  refine ((hb.mul h₁).mul h₂).mono ?_
  rw [fee, dist_comm r a, u.logCard_last]
  exact le_of_eq (by ring)

variable {e : ℕ}

private theorem stack (u : Slip n) {x y w z m : X → Digs n e}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (e * fee u o a r t) := by
  let c (i : Fin e) (d : Digs n e) := d i
  refine ((Bill.prod (s := Finset.univ) fun i _ =>
    u.single (hx.map (c i)) (hy.map (c i)) (hw.map (c i)) (hz.map (c i))
      (hmo.map (c i)) (hmr.map (c i))).mono (by simp)).congr ?_
  intro q _
  rw [Finset.prod_boole]
  simp [funext_iff, c, forall_and]

private theorem relay (u : Slip n) {x m : X → Digs n e}
    (hx : V.Has o x) (hmo : V.Has o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has a (fun q => x q + m q) →
      W.Has r x → W.Has t x → Bill W F p) :
    Bill V F (e * fee u o a r t + p) := by
  let T := Layout.triple r a t (Digs n e)
  refine Bill.tell T (fun q => (x q, x q + m q, x q)) ?_
    (k _ (V.plus_more ..) (fun _ _ _ _ h => h.2.2.1 rfl)
      (fun _ _ _ _ h => h.2.1 rfl) (fun _ _ _ _ h => h.2.2.2 rfl))
  have hy : (V.add T).Has r (fun q => q.2.1) := fun _ _ _ _ h => h.2.1 rfl
  have hw : (V.add T).Has a (fun q => q.2.2.1) := fun _ _ _ _ h => h.2.2.1 rfl
  have hz : (V.add T).Has t (fun q => q.2.2.2) := fun _ _ _ _ h => h.2.2.2 rfl
  refine (u.stack hx.up hy hw hz hmo.up hmr.up).congr ?_
  rintro ⟨q, y, w, z⟩ _
  simp [eq_comm]

end Slip

/-! ## Price per nat of follower -/

namespace Shape

/-- Detour overhead factor. -/
def τ (s : ℕ) : ℝ := (s : ℝ)^(-6 : ℤ)

/-- Unit rate. -/
def rate (P : Shape) (g : Scene) (s : ℕ) := g.wa + 1000 * τ s * P.h^2

variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)

theorem τ_nonneg : 0 ≤ τ s := by unfold τ; positivity

theorem τ_eq_sq : τ s = (delta s)^2 := by
  rw [τ, zpow_neg, zpow_ofNat, delta, inv_pow, ← pow_mul]

include R

namespace Regime

theorem eps_le_τ : eps s ≤ τ s :=
  zpow_le_zpow_right₀ R.one_le (by decide)

theorem τ_le : τ s ≤ 1 :=
  (zpow_le_zpow_right₀ R.one_le (by decide : (-6:ℤ) ≤ 0)).trans_eq (zpow_zero _)

omit R in
private theorem route_est {d c w h τ L T v front chord : ℝ}
    (hd₀ : 0 ≤ d) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hT₀ : 0 ≤ T) (hv₀ : 0 ≤ v)
    (hh : h ≤ 1/100) (hτ : τ ≤ 1) (hc : c ≤ 5) (hw : w ≤ c + 50 * h)
    (hd : d + c ≤ 2 * w + 50 * τ * h)
    (wide : 1 ≤ τ * L) (hT : T ≤ 2 * τ * L) (hv : v ≤ h)
    (hf : front ≤ L + 2 * T + 4 * v)
    (hg : chord ≤ L - 2 * T + v) :
    d * front + c * chord ≤ (w + 1000 * τ * h) * (2 * L) := by
  have gd : d - c ≤ 150 * h := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_right hτ hh₀]
  have gd' : 4 * d + c ≤ 60 := by linarith only [gd, hc, hh]
  have gT := mul_le_mul gd hT hT₀ (by positivity)
  have gv := mul_le_mul gd' hv hv₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hf hd₀, mul_le_mul_of_nonneg_left hg hc₀,
    mul_le_mul_of_nonneg_right hd hL, gT, gv, hh₀, mul_le_mul_of_nonneg_right wide hh₀]

variable [NeZero n]

private theorem slip {r : Plane} (hr : r = g.b ∨ r = g.r) :
    ∃ u : Slip n, u.fee g.o g.a r g.t ≤ P.rate g s * (2 * Real.log n) := by
  have hs : (8:ℝ) ≤ (s : ℝ)^30 := by
    exact le_trans (by linarith only [R.large])
      (pow_le_pow_right₀ R.one_le (by decide : 1 ≤ 30))
  have hN : (8:ℝ) ≤ P.N := hs.trans R.size
  have hone : 1 ≤ Real.log P.N := one_le_log (by linarith only [hN])
  have hL := Real.log_natCast_nonneg n
  have big : 8 * Real.log P.N ≤ Real.log n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hone)).trans
      ((le_div_iff₀ (pow_pos R.pos _)).mp R.digits)
  obtain ⟨u, hu, ht, hT⟩ := Slip.exists_slip P.N (by linarith only [hN]) big
  have hw : Real.log P.N ≤ τ s * Real.log n :=
    le_trans (by rw [eps_eq, ← div_eq_inv_mul]; exact R.digits)
      (mul_le_mul_of_nonneg_right R.eps_le_τ hL)
  refine ⟨u, route_est (v := 1 / u.t) (by positivity) dist_nonneg (sq_nonneg _) hL
    (Real.log_natCast_nonneg u.t) (by positivity) ?_
    R.τ_le R.dist_ot_le R.toGood.wa_le ?_
    (hone.trans hw) (by linarith only [hT, hw]) ?_ ?_ (u.chord_bound hu)⟩
  · nlinarith only [R.h_le, P.h_nonneg]
  · rw [Scene.wa, perim3, dist_comm g.t g.o, R.dist_at, τ_eq_sq]
    rcases hr with rfl|rfl
    · linarith only [R.dist_ab, R.dist_bt, mul_nonneg (sq_nonneg (delta s)) (sq_nonneg P.h)]
    · linarith only [R.detour]
  · rw [h, inv_pow, Real.sq_sqrt R.N_pos.le, ← one_div]
    exact one_div_le_one_div_of_le R.N_pos ht
  · rw [← mul_div_assoc, mul_one]
    exact u.front_bound hu

theorem relay {r : Plane} (hr : r = g.b ∨ r = g.r)
    {e : ℕ} {x m : X → Digs n e}
    (hx : V.Has g.o x) (hmo : V.Has g.o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => x q + m q) →
      W.Has r x → W.Has g.t x → Bill W F p) :
    Bill V F (P.rate g s * logCard (Digs n e) + p) := by
  obtain ⟨u, h⟩ := R.slip hr
  refine (u.relay hx hmo hmr k).mono ?_
  rw [logCard_digs, mul_left_comm]
  gcongr

end Regime
end Shape

variable {I K : Type}

def Mask.follow (L : Mask n I K) := logCard (Digs n L.e) + logCard (Digs n L.f)

namespace Shape

/-- Rate for the masked channel (before using payload budgets). -/
def channel (P : Shape) (g : Scene) (s : ℕ) (L : Mask n I K) :=
  g.wb * logCard L.C + g.wr * logCard L.D + P.rate g s * L.follow

variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)

include R
namespace Regime

theorem width : Width (P.layout g).supp 100 := by
  refine ((width_polygon (n := 4) ![g.o, g.t, g.a, g.b, g.w]).subset
    ((P.supp_layout g).trans ?_)).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim, Fin.sum_univ_succ]
    rw [dist_comm g.t g.a, dist_comm g.b g.w]
    linarith only [R.dist_ab, R.dist_at, R.dist_wb, R.dist_wt, R.dist_ot_le,
      dist_triangle g.w g.t g.o, dist_comm g.o g.t]

theorem quad : Width {g.o, g.r, g.b, g.t} g.wb := by
  have h := width_quad g.o g.r g.b g.t
  rw [R.split] at h
  exact h

/-- Given label at o and slot at o, b, r, supply the two masked reads
and transmit the label to t. -/
theorem transmit [NeZero n] (L : Mask n I K) {i : X → I} {j : X → K}
    (hi : V.Has g.o i) (ho : V.Has g.o j) (hr : V.Has g.r j) (hb : V.Has g.b j)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => L.front (j q) (i q)) →
      W.Has g.b (fun q => L.back (i q)) → W.Has g.t i → Bill W F p) :
    Bill V F (P.channel g s L + p) := by
  rw [channel, Mask.follow, mul_add]
  simp only [add_assoc]
  refine Bill.broadcast (by simp) R.quad (hi.map L.c) (by simp) fun _ u hc => ?_
  refine Bill.broadcast (by simp) (width_triangle g.o g.r g.t)
    ((hi.more u).map L.d) (by simp) fun _ v hd => ?_
  have vu := v.trans u
  have cb := (hc g.b (by simp)).more v
  let μ := Function.uncurry L.μ
  refine R.relay (.inl rfl) ((hi.more vu).map L.E)
    (((ho.pair (hi.map L.c)).more vu).map μ)
    (((hb.more vu).pair cb).map μ)
    fun _ w ae be te => ?_
  let ν (z : K × L.C × L.D) := L.ν z.1 z.2.1 z.2.2
  have rr := ((hc g.r (by simp)).more v).pair (hd g.r (by simp))
  refine R.relay (.inr rfl) ((hi.more (w.trans vu)).map L.F)
    (((ho.pair ((hi.map L.c).pair (hi.map L.d))).map ν).more (w.trans vu))
    ((((hr.more vu).pair rr).map ν).more w)
    fun _ z af _ tf => ?_
  have zw := z.trans w
  refine k _ (zw.trans vu) ((ae.more z).pair af) ((cb.more zw).pair (be.more z)) ?_
  have ct := (hc g.t (by simp)).more (zw.trans v)
  have dt := (hd g.t (by simp)).more zw
  exact fun _ _ hx hy e => L.inj (ct.pair (dt.pair ((te.more z).pair tf)) hx hy e)

/-! ## Assessing the discount

* The reset triangle discount on D gives gain ≥ s^-5.
* The follower detour excess costs ≤ 2000 τ.
* For the main rates, first charge all of I at wb, then the followers
  an additional (wa-wb). The follower budget controls this additional
  charge against the A payload, while the label budget offsets charging
  wb (rather than just chord rate) against total payload.
-/

variable {L : Mask n I K} (H : L.Valid s (logCard P.A) P.N)
include H

private theorem gain :
    (s : ℝ)^(-5 : ℤ) ≤ (g.wb - g.wr) * logCard L.D := by
  calc
    _ = delta s / (s : ℝ)^2 := by
      rw [delta, zpow_neg, zpow_ofNat, show 5 = (3:ℕ)+2 from rfl, pow_add, mul_inv,
        div_eq_mul_inv]
    _ = (delta s * P.h^2) * (P.N / (s : ℝ)^2) := by
      rw [← mul_div_assoc, mul_assoc, R.sq_mul, mul_one]
    _ ≤ (delta s * P.h^2) * logCard L.D :=
      mul_le_mul_of_nonneg_left H.saving (mul_nonneg delta_nonneg (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [R.gap]) (logCard_nonneg _)

omit R in
private theorem follow_le : L.follow ≤ logCard P.A + P.N * eps s := by
  rw [eps_eq, ← div_eq_mul_inv]
  exact H.budget

private theorem detour_loss :
    1000 * τ s * P.h^2 * L.follow ≤ 2000 * τ s := by
  have a : logCard P.A ≤ P.N := le_add_of_nonneg_right (logCard_nonneg _)
  have hf : L.follow ≤ 2 * P.N := by
    linarith only [a, follow_le H, mul_le_mul_of_nonneg_left R.eps_le R.N_pos.le]
  have ht : 0 ≤ τ s := τ_nonneg
  calc
    _ ≤ 1000 * τ s * P.h^2 * (2 * P.N) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 2000 * τ s * (P.h^2 * P.N) := by ring
    _ = _ := by rw [R.sq_mul, mul_one]

omit H in
private theorem overhead {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 50 * P.h^2)
    (hx : x ≤ P.N * eps s) : c * x ≤ 50 * eps s := by
  calc
    _ ≤ c * (P.N * eps s) := mul_le_mul_of_nonneg_left hx hc
    _ ≤ (50 * P.h^2) * (P.N * eps s) :=
      mul_le_mul_of_nonneg_right hc' (mul_nonneg R.N_pos.le eps_nonneg)
    _ = _ := by rw [mul_assoc, ← mul_assoc (P.h^2), R.sq_mul, one_mul]

omit H in
theorem wb_le : g.wb ≤ 10 := by
  have h : P.h^2 ≤ 1/100 := by nlinarith only [P.h_nonneg, R.h_le]
  linarith only [R.toGood.wb_le_wa, R.toGood.wa_le, R.dist_ot_le, h]

theorem channel_bound (hi : logCard I ≤ P.N * (1 + eps s)) :
    P.channel g s L ≤ dist g.o g.t * logCard I +
      (g.wa - g.wb) * logCard P.A + (g.wb - dist g.o g.t) * P.N +
      110 * eps s + 2000 * τ s - (s : ℝ)^(-5 : ℤ) := by
  have hpad : logCard L.C + logCard L.D + L.follow ≤ logCard I + eps s := by
    rw [Mask.follow, ← add_assoc]
    exact H.padding
  have hc := g.chord_le_wb
  have hw : 0 ≤ g.wb := dist_nonneg.trans hc
  have h₁ : (g.wa - g.wb) * (L.follow - logCard P.A) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr R.toGood.wb_le_wa) (by linarith only [R.toGood.wa_le, hc])
      (by linarith only [follow_le H])
  have h₂ : (g.wb - dist g.o g.t) * (logCard I - P.N) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr hc) (by linarith only [R.toGood.wb_le_wa, R.toGood.wa_le])
      (by linarith only [hi])
  rw [channel, rate]
  have hwε := mul_le_mul_of_nonneg_right R.wb_le (eps_nonneg (s := s))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hpad hw, hwε, R.gain H, R.detour_loss H]

omit H in
private theorem margin :
    233 * eps s + 2000 * τ s + (s : ℝ)^(-7 : ℤ) ≤ (s : ℝ)^(-5 : ℤ) := by
  have k : 2234 * τ s ≤ (s : ℝ)^(-5 : ℤ) := R.absorb (by norm_num) (by decide)
  have h : (s : ℝ)^(-7 : ℤ) ≤ τ s := zpow_le_zpow_right₀ R.one_le (by decide)
  linarith only [h, k, R.eps_le_τ]

/-- Total cost estimate for a clean braid (to be constructed). -/
theorem channel_budget {m z : ℝ} (hi : logCard I ≤ P.N * (1 + eps s))
    (hm : m ≤ P.N / (s : ℝ)^30) (hd : logCard P.Msg = logCard I + (m + z)) :
    5 * logCard P.Rail + 3 * eps s +
      (((dist g.o g.t + 100 * P.h^2) * m + P.channel g s L) +
        (dist g.o g.t * z + 20 * eps s))
      ≤ P.aim g - (s : ℝ)^(-7 : ℤ) := by
  have hu : (50 * P.h^2) * m ≤ 50 * eps s :=
    R.overhead (by positivity) le_rfl (by rw [eps_eq, ← div_eq_mul_inv]; exact hm)
  have hv := R.channel_bound H hi
  rw [N] at hv
  rw [R.aim_eq, hd]
  linarith only [hu, hv, R.margin]

end Regime
end Shape

end OAI.NumberTheory.Transcendence.Exponential.Braid
