module

public import OAI.NumberTheory.ShaFiniteness.Arch.Bracket

/-!
# Tapered cuts

Given a margin m within each stripe, taper at a parameter p between 0
and m. Use the first n-m+p cells of every stripe, and read the input
cut after shifting back p cells (truncated within the stripe).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.Canvas

open OAI.NumberTheory.HeckeWeil.AR NumberField Stage Obj Paint

variable {D : Script} {S : Square D} {n : ℕ} {w : ℝ} {t : Tape S}
    (c : Canvas t n w)
    {p q m : ℕ} {f : D.R}

def retreat (p : ℕ) := D.pow c.q (-(c.span p))

lemma retreat_rat (p) : (c.retreat p).Rat D.n := D.rat_pow ..

lemma retreat_pure (p) : (c.retreat p).Pure := Op.pure_qpow ..

lemma retreat_add (p q) : c.retreat (p+q) = c.retreat p * c.retreat q := by
  rw [retreat, span_add, neg_add, D.pow_add]
  rfl

lemma retreat_rate (p) : Rate (wet D (c.retreat p)) 0 :=
  (rate_pow D _ _).mono (neg_nonpos.mpr (c.span_nonneg p))

lemma rate_scaled (hf : f.Good D.n) (hp : f.Pure) (hc : f.cost D.n ≤ c.span p) :
    Rate (wet D (c.retreat p * f)) 0 :=
  (Ticket.slow c.wide.le hf hp hc).rate

def back (p : ℕ) := c.bracket (wet D (c.retreat p))

def front (m p : ℕ) := (c.tiles.screen (Stripe.low n (n-m+p))).range

def taper (m p : ℕ) (X : t.Cut) :=
  c.front m p ⊓ (c.back p).comap X

lemma len_screen (s) : len (c.tiles.screen s).range = s.card / (4*n : ℝ) := by
  have e (i) : len (c.tiles.e i).range = 1 / ((4*n : ℕ) : ℝ) := c.palette.rank i
  simp [Tiles.len_screen,e,div_eq_mul_inv]

lemma len_front (hm : m ≤ n) (hp : p ≤ m) :
    len (c.front m p) = 1 - (m-p : ℝ) / n := by
  rw [front, c.len_screen, Stripe.card_low (by omega)]
  have := c.many
  push_cast [hm]
  field_simp
  ring

variable [t.Register] {X Y : t.Cut}

lemma back_eq (hp : p ≤ n) :
    c.back p = c.compress (t.act (c.retreat p)) := by
  have e := c.bracket_slow Op.good_one Op.pure_one (by simpa using c.span_nonneg p)
    ((c.span_le hp).trans (le_add_of_nonneg_right c.wide.le))
  rwa [mul_one] at e

lemma back_zero : c.back 0 = 1 := by
  rw [back,retreat,span_zero,neg_zero,D.pow_zero,wet_one,bracket_one]

lemma commute_back (hp : p ≤ n) (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) :
    Commute (t.act f) (c.back p) := by
  rw [back_eq _ hp]
  exact c.tiles.commute_keep (fun i => c.palette.commute i hf hc)
    (t.act_commute hf.rat (c.retreat_rat p) (Op.qpow_commute ..).symm) _

lemma ker_back (hp : p ≤ n) : len (c.back p).ker ≤ (p : ℝ) / n := by
  let s := (Stripe.low n p)ᶜ
  have hs : len (c.tiles.screen s).range = 1 - (p : ℝ) / n := by
    rw [c.len_screen, Finset.card_compl, Stripe.card_low hp, Fintype.card_fin]
    push_cast [show 4*p ≤ 4*n by omega]
    have := c.many
    field_simp
  have e : c.back p * c.tiles.screen s = t.act (c.retreat p) * c.tiles.screen s := by
    rw [c.back_eq hp]
    refine c.tiles.keep_self_screen fun i j hj h => ?_
    have ht := c.shift_ne (c.retreat_rat p) p h
    rw [retreat, ← D.pow_add, add_neg_cancel, D.pow_zero, t.act_one] at ht
    exact Stripe.backward (c.tiles.cell_diag (fun _ => .one_left _) ht)
      (by simpa [s,Stripe.mem_low] using hj)
  have h := len_mono ((c.back p).map_mono (le_top (a := (c.tiles.screen s).range)))
  rw [← Hom.map_top (c.tiles.screen s), ← Hom.mul_map, e, Hom.mul_map,
    Hom.map_top (c.tiles.screen s),
    Hom.len_map_of_injective (t.act_scalar_bijective (c.retreat_rat p)
      (D.scalar_pow ..) (D.pow_ne_zero _ _)).1, hs] at h
  have ht := (c.back p).rank ⊤
  rw [t.len_top,top_inf_eq] at ht
  linarith only [h,ht]

lemma dist_taper (hm : m ≤ n) (hp : p ≤ m) (hx : (c.back p).Stable X) :
    dist (c.taper m p X) X ≤ (m : ℝ) / n := by
  have hk := ((c.back p).gc ..).mp hx
  rw [dist_eq_d1, d1, taper]
  nth_rw 1 [show (m : ℝ)/n = (p:ℝ)/n + (m-p : ℝ)/n by ring]
  apply add_le_add
  · refine (gap_mono_left inf_le_right _).trans (le_trans ?_ (c.ker_back (hp.trans hm)))
    have h := (c.back p).rank ((c.back p).comap X)
    rw [inf_eq_right.mpr (Hom.ker_le_comap ..), Hom.map_comap] at h
    rw [gap_of_ge hk, ← h, add_sub_right_comm]
    exact add_le_of_nonpos_left (sub_nonpos.mpr (len_mono inf_le_right))
  · simpa [gap_of_ge le_top, t.len_top, c.len_front hm hp, gap_of_le hk] using
      gap_inf_le ⊤ X (c.front m p) ((c.back p).comap X)

omit [t.Register] in
lemma stable_front (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) (m p) :
    (t.act f).Stable (c.front m p) :=
  c.tiles.map_screen fun i j hj h => by
    rw [c.tiles.cell_diag (fun i => c.palette.commute i hf hc) h]; exact hj

lemma stable_taper (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) (hp : p ≤ n)
    (hx : (t.act f).Stable X) : (t.act f).Stable (c.taper m p X) :=
  (c.stable_front hf hc m p).inf (hx.comap (c.commute_back hp hf hc).eq)


lemma map_taper (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) (hi : Function.Bijective (t.act f))
    (hp : p ≤ n) (X : t.Cut) :
    (t.act f).map (c.taper m p X) = c.taper m p ((t.act f).map X) := by
  rw [taper, Hom.map_inf_of_injective hi.1, (c.stable_front hf hc m p).map_eq hi.1,
    Hom.map_comap_eq hi.2 hi.1 (c.commute_back hp hf hc).symm.eq]
  rfl

variable [IsTotallyComplex D.K]

lemma back_add (p q) : c.back (p+q) = c.back p * c.back q := by
  rw [back,retreat_add,wet_mul D (c.retreat_pure p) (c.retreat_pure q),
    c.bracket_mul (c.retreat_rate _) (c.retreat_rate _)]
  rfl

lemma taper_mono (hxy : X ≤ Y) (hp : p ≤ q)
    (hy : (c.back (q-p)).Stable Y) :
    c.taper m p X ≤ c.taper m q Y := by
  apply inf_le_inf
  · exact c.tiles.screen_mono (fun _ hi =>
      Stripe.mem_low.mpr ((Stripe.mem_low.mp hi).trans_le (by omega)))
  · rw [← Nat.sub_add_cancel hp,c.back_add,Hom.mul_comap]
    exact Hom.comap_mono _ (hxy.trans ((Hom.gc ..).mp hy))

omit [IsTotallyComplex D.K] in
lemma gap_taper (hm : m ≤ n) (hp : p ≤ q) (hq : q ≤ m)
    (hf : f.Good D.n) (hu : f.Pure) (hc : f.cost D.n ≤ c.span (q-p)) (X Y : t.Cut) :
    gap ((t.act f).map (c.taper m p X)) (c.taper m q Y) ≤
      gap ((c.bracket (wet D (c.retreat (q-p) * f))).map X) Y := by
  let L (k : ℕ) := Stripe.low n (n-m+k)
  have hcell (i j) (hj : j ∈ L p) (h : c.tiles.cell (t.act f) i j ≠ 0) :
      i.stripe = j.stripe ∧ i ∈ L q := by
    obtain ⟨a,ha,e⟩ := c.speed hf hc h
    have hj' := Stripe.mem_low.mp hj
    obtain ⟨he,hk⟩ := Stripe.forward e (by omega)
    exact ⟨he.symm, Stripe.mem_low.mpr (by omega)⟩
  have hle : (t.act f).map (c.taper m p X) ≤ c.front m q :=
    ((t.act f).map_mono inf_le_left).trans
      (c.tiles.map_screen fun i j hj h => (hcell i j hj h).2)
  nth_rw 2 [taper]
  rw [gap_eq, ← inf_assoc, inf_eq_left.mpr hle, ← gap_eq, ← Hom.gap_map,
    ← Hom.mul_map]
  refine gap_mono_left ?_ _
  let B := c.bracket (wet D (c.retreat (q-p) * f))
  have hb : B * c.back p = c.compress (t.act (c.retreat q) * t.act f) := by
    have h₁ := (Ticket.slow (q := c.q) c.wide.le hf hu hc).pad
      (c.span_le (show q-p ≤ n by omega))
    have h₂ := (Ticket.slow (D := D) (q := c.q) c.wide.le Op.good_one Op.pure_one
      (by simpa using c.span_nonneg p)).pad (c.span_le (show p ≤ n by omega))
    rw [mul_one] at h₂
    rw [← retreat] at h₁ h₂
    dsimp only [B]
    rw [back, c.bracket_eq h₁ (le_add_of_nonneg_right c.wide.le),
      c.bracket_eq h₂ (le_add_of_nonneg_right c.wide.le),
      ← c.compress_mul h₁ h₂]
    have hcom : Commute (c.retreat p) f := Op.qpow_commute ..
    rw [mul_assoc, hcom.symm.eq, ← mul_assoc, ← retreat_add, Nat.sub_add_cancel hp,
      t.act_mul (c.retreat_rat q) hf.rat]
  have he : B * c.back p * c.tiles.screen (L p) =
      c.back q * t.act f * c.tiles.screen (L p) := by
    rw [hb, c.back_eq (hq.trans hm)]
    exact c.tiles.keep_restr_mul _ fun i j hj h => (hcell i j hj h).1
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy⟩ := Hom.mem_range.mp hx.1
  rw [← hy, ← Hom.mul_apply, ← he, Hom.mul_apply, hy, Hom.mul_apply]
  exact Hom.map_mem B hx.2

end OAI.NumberTheory.ShaFiniteness.Arch.Canvas
