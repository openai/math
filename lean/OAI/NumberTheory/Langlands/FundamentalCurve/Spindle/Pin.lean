module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Listen
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Horizontal constrained winners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


namespace Rent

section
variable {P : Type} [Lattice P] [Ranked P]

def breach (l h x : P) := gap l x + gap x h

def cost (t : ℝ) (n : ℕ) (l h x : P) := t * rk x + n * breach l h x

def bid (t : ℝ) (n : ℕ) (l h x : P) (d : EReal) : EReal :=
  d + ↑(-cost t n l h x)

theorem mono (t : ℝ) {m n : ℕ} (e : m ≤ n) (l h x : P) (d) :
    bid t n l h x d ≤ bid t m l h x d := by
  apply add_le_add_right
  rw [EReal.coe_le_coe_iff, neg_le_neg_iff]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast e)
    (add_nonneg (gap_nonneg ..) (gap_nonneg ..))) _

theorem bid_inside {x l h : P} (a : l ≤ x) (b : x ≤ h) (t : ℝ) (n : ℕ) (d) :
    bid t n l h x d = d - ↑(t * rk x) := by
  rw [bid, cost, breach, gap_eq_zero.mpr a, gap_eq_zero.mpr b, add_zero, mul_zero, add_zero,
    EReal.coe_neg, sub_eq_add_neg]

theorem inside {t : ℝ} {v : EReal} (hv : v ≠ ⊥) {x l h : P} {d : EReal}
    (hd : d ≠ ⊤) (k : ∀ n, v ≤ bid t n l h x d) : l ≤ x ∧ x ≤ h := by
  have p := gap_nonneg l x
  have q := gap_nonneg x h
  suffices breach l h x ≤ 0 by
    unfold breach at this
    exact ⟨gap_eq_zero.mp (by linarith), gap_eq_zero.mp (by linarith)⟩
  by_contra! e
  obtain ⟨a,_,ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hv)
  obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hd)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a-t*rk x)/(breach l h x))
  have w := (ha.le.trans (k n)).trans (add_le_add hb.le le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, cost] at w
  linarith [(div_lt_iff₀ e).mp hn]

end

open scoped NNReal
variable {R : Arith}

private theorem all_iff (B : R.Bundle) (r t : ℝ) (n : ℕ) (l h : B.Cut) (v : EReal) :
    (∀ x : B.Cut, bid t n l h x (B.d x + ↑(r * rk x)) ≤ v) ↔
      B.tiltSup [(n,l),(n,h)] (t+n-r) ≤ v + ↑((n : ℝ) * rk l) := by
  rw [Bundle.tiltSup, iSup_le_iff]
  refine forall_congr' fun x => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    NNReal.coe_natCast]
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  suffices bid t n l h x (B.d x + ↑(r * rk x)) =
      B.d x + ↑(n * rk (l ⊓ x) + n * rk (h ⊓ x)) - ↑((t+n-r)*rk x) - ↑((n:ℝ)*rk l)
    from this ▸ Iff.rfl
  unfold bid cost breach gap
  simp only [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, inf_comm x h]
  congr 2
  ring

end Rent

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

open Rent

include c in
theorem transfer (a : Port D X) (i : I) (l h : (a.y i).Cut) (t : ℝ) (n : ℕ) (v : EReal) :
    (∀ x, bid t n l h x (tone a i x) ≤ v) ↔
    ∀ x, bid t n ((air D).g.sub l) ((air D).g.sub h) x (a.score i x) ≤ v := by
  erw [all_iff (a.y i) (a.c i) t n l h v,
    all_iff (a.paint i) (a.c i) t n ((air D).g.sub l) ((air D).g.sub h) v,
    c.good.strong (a.y i) [(n,l),(n,h)], (res D).realize.rk_g_sub]

theorem bid_glow (a : Port D X) (i : I) (l h x : (a.y i).Cut) (t : ℝ) (n : ℕ) :
    bid t n ((air D).g.sub l) ((air D).g.sub h) ((air D).g.sub x)
      (((a.rope c.v).B i).d ((air D).g.sub x)) =
    bid t n l h x (tone a i x) := by
  rw [rope_score, c.score_tone]
  unfold bid cost breach gap
  rw [← (air D).exactG.sub_inf, ← (air D).exactG.sub_inf]
  simp only [air]
  erw [(res D).realize.rk_g_sub, (res D).realize.rk_g_sub,
    (res D).realize.rk_g_sub, (res D).realize.rk_g_sub]

omit [R.NeutralTensor] in
theorem rope_bid {X : Raw U R} {z : Rope X} (h : z.Stable) (p q r : z.Cuts)
    (t : ℝ) (n : ℕ) :
    Tendsto (fun i => bid t n (p i) (q i) (r i) ((z.B i).d (r i))) U.f
      (𝓝 (bid t n (z.cut p) (z.cut q) (z.cut r) (z.value r))) := by
  have b (u v : z.Cuts) :
      Tendsto (fun i => gap (u i) (v i)) U.f (𝓝 (gap (z.cut u) (z.cut v))) := by
    unfold gap
    rw [← h.cut_inf]
    exact (h.cut_rk u).sub (h.cut_rk _)
  have d : Tendsto (fun i => cost t n (p i) (q i) (r i)) U.f
      (𝓝 (cost t n (z.cut p) (z.cut q) (z.cut r))) :=
    ((h.cut_rk r).const_mul t).add (((b p r).add (b r q)).const_mul _)
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    ((z.tendsto_value r).prodMk_nhds (EReal.tendsto_coe.mpr d.neg))

include c in
theorem transfer_bound (a : Port D X) (i : I) (t v : ℝ) :
    (∀ x, tone a i x ≤ ↑(v + t * rk x)) ↔
    (∀ x, a.score i x ≤ ↑(v + t * rk x)) := by
  have h := c.transfer a i ⊥ ⊥ t 0 v
  have w (d : EReal) (u : ℝ) : d + ↑(-u) ≤ (v : EReal) ↔ d ≤ ↑(v + u) := by
    rw [EReal.coe_neg, ← sub_eq_add_neg, EReal.sub_le_iff_le_add
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), EReal.coe_add]
  simpa only [bid, cost, Nat.cast_zero, zero_mul, add_zero, w] using! h

variable [U.CI]

private theorem match_bid (h : a.Valid) (p q : Feed a) (t : ℝ)
    (K : Sb (amber U R X)) (lh : c.readout p ≤ K) (rh : K ≤ c.readout q)
    (v : EReal) (hv : v ≠ ⊥) (kv : a.d K - ↑(t * rk K) = v) :
    ∃ r : Feed a, ∀ n, v ≤ bid t n (c.readout p) (c.readout q) (c.readout r) (c.signal r) := by
  obtain ⟨s,w⟩ := (h.calm c.v).wins c.l K
  obtain ⟨j,hj,kj,tj⟩ := exists_seq_strictMono_tendsto' (bot_lt_iff_ne_bot.mpr hv)
  have step (n : ℕ) : ∀ᶠ i in U.f, ∃ x, j n < bid t n (p i) (q i) x (tone a i x) := by
    have b := rope_bid (h.calm c.v).stable (c.glow p) (c.glow q) s t n
    erw [w.eq, w.val, rope_d, bid_inside lh rh, kv] at b
    filter_upwards [b.eventually (lt_mem_nhds (kj n).2)] with i hi
    rw [rope_score] at hi
    by_contra! no
    exact hi.not_ge ((c.transfer a i (p i) (q i) t n (j n)).mp no _)
  obtain ⟨r,kr⟩ := U.saturation_nat
    (P := fun i n x => j n ≤ bid t n (p i) (q i) x (tone a i x)) (fun n =>
      (step n).mono fun _ ⟨x,e⟩ => ⟨x, fun k hk =>
        ((hj hk).trans e).le.trans (Rent.mono _ hk.le ..)⟩)
  refine ⟨r, fun n => le_of_tendsto tj ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  refine ge_of_tendsto (rope_bid (h.calm c.v).stable (c.glow p) (c.glow q)
    (c.glow (a := a) r) t n) ?_
  filter_upwards [kr m] with i hi
  erw [c.bid_glow a i (p i) (q i) (r i)]
  exact hi.trans (Rent.mono _ hm ..)

theorem match_between (h : a.Valid) {L H K} (pl : Plain D L) (ph : Plain D H)
    (t : ℝ) (lk : L ≤ K) (kh : K ≤ H) :
    ∃ r : Feed a, c.readout r ∈ Set.Icc L H ∧
      a.d K - ↑(t * rk K) ≤ c.signal r - ↑(t * rk (c.readout r)) := by
  obtain ⟨p,rfl⟩ := c.of_plain h pl
  obtain ⟨q,rfl⟩ := c.of_plain h ph
  by_cases e : a.d K - ↑(t * rk K) = ⊥
  · exact ⟨p, ⟨le_rfl, lk.trans kh⟩, e.trans_le bot_le⟩
  obtain ⟨r,k⟩ := c.match_bid h p q t K lk kh _ e rfl
  have f : c.signal r ≠ ⊤ := ne_top_of_le_ne_top (c.d_ne_top h _) (c.signal_le r)
  obtain ⟨u,v⟩ := inside e f k
  exact ⟨r, ⟨u,v⟩, (k 0).trans_eq (bid_inside u v _ _ _)⟩

theorem plain_wins (h : a.Valid) {K} (pk : Plain D K) :
    ∃ p : Feed a, c.Wins p K := by
  obtain ⟨p,⟨u,v⟩,f⟩ := c.match_between h pk pk 0 le_rfl le_rfl
  obtain rfl := le_antisymm u v
  exact ⟨p,(c.wins_iff ..).mpr ⟨rfl,(c.signal_le p).antisymm (by simpa using f)⟩⟩

include c in
theorem unique (h : a.Valid) (L H K : Sb (amber U R X)) (t : ℝ) (lk : L ≤ K) (kh : K ≤ H)
    (pl : Plain D L) (ph : Plain D H)
    (best : ∀ B ∈ Set.Icc L H, K ≠ B → a.degree.net t B < a.degree.net t K) :
    Plain D K := by
  obtain ⟨p,e,f⟩ := c.match_between h pl ph t lk kh
  have eq : K = c.readout p := by
    by_contra w
    have lt := best _ e w
    rw [Degree.net, Degree.net, a.degree_apply (c.ok h), a.degree_apply (c.ok h)] at lt
    exact lt.not_ge (f.trans (add_le_add_left (c.signal_le p) _))
  exact eq.symm ▸ c.plain p

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
