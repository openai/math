module

public import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar

/-!
# A yaw ray at a counter
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set Filter Topology

section

/-!
Scalar lemmas for moving a yaw charge `z` by a rational buffer `d→0`.
The sweep horizon `H` tends to infinity; buffer must dominate two
annual errors, and with that horizon buy strictly more than the fixed
width `W`. The construction keeps these properties pointwise, not
just eventually.
-/

variable {I : Type*} {l : Filter I}

def Null (l : Filter I) (d : I → ℚ) : Prop :=
  Tendsto (fun i => (d i : ℝ)) l (𝓝 0)

lemma Null.rat {d} (hd : Null l d) : Tendsto d l (𝓝 0) := by
  rw [Rat.isEmbedding_coe_real.isInducing.tendsto_nhds_iff, Rat.cast_zero]
  exact hd

lemma runway {H : I → ℝ} (hH : Tendsto H l atTop) (h : ∀ i, 0 < H i)
    {e f} (he : Null l e) (hf : Null l f) (W : ℝ) :
    ∃ d, Null l d ∧ ∀ i, 0 < d i ∧ e i < d i ∧ f i < d i ∧ W < (d i : ℝ) * H i := by
  let g i := max (max 0 (e i : ℝ)) (max (f i : ℝ) (W / H i))
  unfold Null at *
  have w := (tendsto_const_nhds (x := W)).div_atTop hH
  have v := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hH
  have hg : Tendsto g l (𝓝 0) := by
    simpa only [max_self] using ((tendsto_const_nhds (x := (0:ℝ))).max he).max (hf.max w)
  choose d hd using fun i => exists_rat_btwn
    ((lt_add_iff_pos_right _).mpr (one_div_pos.mpr (h i)) : g i < g i + 1 / H i)
  refine ⟨d,tendsto_of_tendsto_of_tendsto_of_le_of_le hg ?_ (fun i => (hd i).1.le)
    (fun i => (hd i).2.le),?_⟩
  · simpa using hg.add v
  · intro i
    simpa [g, div_lt_iff₀ (h i), and_assoc] using (hd i).1

lemma Null.slack {d} (hd : Null l d) {z a : ℚ} (ha : z < a) :
    ∀ᶠ i in l, z + 2 * d i < a := by
  have hz : Tendsto (fun i => z + 2 * d i) l (𝓝 z) := by
    simpa using (hd.rat.const_mul 2).const_add z
  exact hz.eventually (gt_mem_nhds ha)

lemma Null.earn {d} (hd : Null l d)
    (earn : ℚ → ℝ) {z} (hc : ContinuousAt earn z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ t, |t-z| ≤ 2 * d i → |earn t - earn z| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε he
  have htt : Tendsto (fun i => 2 * (d i : ℝ)) l (𝓝 0) := by
    unfold Null at hd
    simpa using hd.const_mul 2
  filter_upwards [htt.eventually (gt_mem_nhds hδ)] with i hi
  intro t ht
  rw [← Real.dist_eq]
  apply h
  rw [Rat.dist_eq]
  refine lt_of_le_of_lt ?_ hi
  exact_mod_cast ht

end

open Supply AG Wall Lab

/-!
The horizontal width trigonometry and a vertical ray `a` distributed
across these widths. `a.ray z` moves along that ray with yaw coordinate
`z`. The extra, independent direction `coin` buys an exact scalar.
`pocket` is the width-vs-ray feasibility criterion; effective toll
on the ray, and Live through the XP width aperture.
-/

variable {R : Roster} {S : Shape R} {F : Face} {Q : Counter S F}

def cost (u : Q.Yaw) := Q.costs.cost (qr u)

lemma cost_add (u v : Q.Yaw) : cost (u + v) = cost u + cost v := by
  rw [cost, map_add, map_add]; rfl

lemma cost_sub (u v : Q.Yaw) : cost (u - v) = cost u - cost v := by
  rw [cost, map_sub, map_sub]; rfl

lemma cost_smul (u : Q.Yaw) (q : ℚ) : cost (q • u) = q • cost u := by
  rw [cost, map_smul, Q.costs.cost.map_smul_of_tower]; rfl

lemma eff_iff (u : Q.Yaw) : Q.ledger.eff u ↔ VDivR.Eff (cost u) := Iff.rfl

lemma fee_label (x : Col → ℚ) (u : Q.Yaw) :
    Q.fee (qr (Q.ledger.label x u)) = cost u := rfl

structure Axis (Q : Counter S F) where
  unit : Q.Yaw

namespace Axis
variable (a : Axis Q)

def fee := cost a.unit

def ray : ℚ →+ Q.Yaw where
  toFun z := z • a.unit
  map_add' _ _ := add_smul _ _ _
  map_zero' := zero_smul _ _

lemma cost_ray (z : ℚ) : cost (a.ray z) = z • a.fee := cost_smul _ _

def Metered (n : ℕ+) : Prop :=
  VDivR.Eff a.fee ∧ VDivR.Eff ((n : ℕ) • VDivR.scalar _ - a.fee)

lemma exists_fee {e} (h : Q.costs.Full) (he : VDivR.Eff e) : ∃ a : Axis Q, a.fee = e := by
  obtain ⟨d, hd⟩ := h.range_eCost he
  exact ⟨⟨d.val⟩, hd⟩

/-- Every XP ticket, and the nonnegative ray itself. -/
structure Pocket (κ : ℚ) : Prop where
  eff {z} : 0 ≤ z → Q.ledger.eff (a.ray z)
  live {x z} : XP.Live F κ x z → Q.ledger.live x (a.ray z)

end Axis

def coin (Q : Counter S F) : ℚ →+ Q.Yaw :=
  (Axis.mk (Q := Q) Q.costs.top).ray

lemma cost_coin (t : ℚ) : cost (coin Q t) = t • VDivR.scalar _ := by
  change cost (t • Q.costs.top) = _
  rw [cost_smul, cost, Q.costs.cost_top]

lemma eff_coin {t : ℚ} (ht : 0 ≤ t) : Q.ledger.eff (coin Q t) := by
  rw [eff_iff, cost_coin]
  exact (VDivR.eff_scalar _).smul ht

lemma cl_coin (t : ℚ) : Q.M.cl (cost (coin Q t)) = 0 := by
  rw [cost_coin, Q.M.cl.map_smul_of_tower, Q.M.cl_scalar, smul_zero]

def buffer (Q : Counter S F) (n : ℕ+) (d : ℚ) : Q.Yaw :=
  coin Q (d * (n : ℕ))

lemma cost_buffer (n : ℕ+) (d : ℚ) :
    cost (buffer Q n d) = d • (n : ℕ) • VDivR.scalar _ := by
  rw [buffer, cost_coin, mul_smul, Nat.cast_smul_eq_nsmul]

lemma Axis.Metered.diff {a : Axis Q} {n} (h : a.Metered n)
    {d} (hd : 0 ≤ d) : Q.ledger.eff (buffer Q n d - a.ray d) := by
  rw [eff_iff, cost_sub, cost_buffer, a.cost_ray, ← smul_sub]
  exact h.2.smul hd

def pack (F : Face) (x : Col → ℚ) : F → ℝ := qr (F.pack x)

lemma pack_apply (x : Col → ℚ) (c : F) : pack F x c = x c := rfl

lemma pack_nonneg {x : Col → ℚ} (hx : 0 ≤ x) : 0 ≤ pack F x :=
  fun c => Rat.cast_nonneg.mpr (hx c.val)

lemma pack_pos (hF : Nonempty F) {x : Col → ℚ} (hx : F.White x) : 0 < pack F x := by
  obtain ⟨⟨⟨r,j⟩,hr⟩⟩ := hF
  obtain ⟨k,hk⟩ := hx.positive r (Finset.mem_image.mpr ⟨_,hr,rfl⟩)
  have h : (r,k) ∈ F := by
    by_contra hn
    exact hk.ne' (hx.supports _ hn)
  exact Pi.lt_def.mpr ⟨pack_nonneg hx.nonneg, ⟨(r,k),h⟩, Rat.cast_pos.mpr hk⟩

def Pays (x : Col → ℚ) (u : Q.Yaw) : Prop :=
  Q.L (pack F x) - Q.M.cl (cost u) ∈ Q.M.special.gd.weak

lemma live_iff {x : Col → ℚ} {u : Q.Yaw} :
    Q.ledger.live x u ↔ F.supports x ∧
    (0 ≤ pack F x ∧ VDivR.Effective (cost u) ∧ Pays x u) ∧ pack F x ≠ 0 := by
  rw [Counter.live_iff, Counter.Live, Counter.Silver, Q.H_apply, Q.width_qr,
    Q.width_label, fee_label]
  rfl

lemma Pays.live {x u} (h : Pays (Q := Q) x u) (hF : Nonempty F)
    (hx : F.White x) (hu : Q.ledger.eff u) : Q.ledger.live x u := by
  have w := pack_pos hF hx
  exact live_iff.mpr ⟨hx.supports, ⟨w.le, ((eff_iff u).mp hu).effective, h⟩, w.ne'⟩

lemma live_coin {x u} (h : Q.ledger.live x u) {t : ℚ} (ht : 0 ≤ t) :
    Q.ledger.live x (u + coin Q t) := by
  obtain ⟨hs,⟨hn,he,hp⟩,hne⟩ := live_iff.mp h
  refine live_iff.mpr ⟨hs, ⟨hn,?_,?_⟩, hne⟩
  · rw [cost_add]
    exact he.add (((eff_iff _).mp (eff_coin ht)).effective)
  · rw [Pays, cost_add, map_add, cl_coin, add_zero]
    exact hp

lemma live_buffer {x u} (h : Q.ledger.live x u) {d} (hd : 0 ≤ d) (n : ℕ+) :
    Q.ledger.live x (u + buffer Q n d) :=
  live_coin h (mul_nonneg hd (Nat.cast_nonneg _))

/-! ### Width clearance -/

variable {κ κ' z : ℚ} {x : Col → ℚ}

lemma sum_pos (hF : Nonempty F) (hx : F.White x) : 0 < ∑ c ∈ F, x c := by
  obtain ⟨-,c,h⟩ := Pi.lt_def.mp (pack_pos hF hx)
  exact Finset.sum_pos' (fun _ _ => hx.nonneg _) ⟨c.val,c.property,Rat.cast_pos.mp h⟩

lemma live_mono (h : XP.Live F κ x z) (hk : κ ≤ κ') : XP.Live F κ' x z :=
  ⟨h.white, h.nonneg, h.le.trans (mul_le_mul_of_nonneg_right hk
    (Finset.sum_nonneg fun _ _ => h.white.nonneg _))⟩

/-- Clearance at the tested aperture with strict yaw margin. -/
structure Spare (F : Face) (κ : ℚ) (x : Col → ℚ) (z : ℚ) : Prop where
  white : F.White x
  nonneg : 0 ≤ z
  lt : z < XP.cap F κ x

lemma spare_of_lt (hF : Nonempty F) (h : XP.Live F κ x z) (hk : κ < κ') :
    Spare F κ' x z :=
  ⟨h.white, h.nonneg, h.le.trans_lt
    (mul_lt_mul_of_pos_right hk (sum_pos hF h.white))⟩

lemma Spare.live (h : Spare F κ x z) : XP.Live F κ x z :=
  ⟨h.white,h.nonneg,h.lt.le⟩

lemma Spare.runway {I : Type*} {l : Filter I} (h : Spare F κ x z)
    {d} (hd : Null l d) :
    ∀ᶠ i in l, ∀ u ∈ Icc 0 (z + 2 * d i), XP.Live F κ x u := by
  filter_upwards [hd.slack h.lt] with i hi
  exact fun _ hu => ⟨h.white,hu.1,hu.2.trans hi.le⟩

/-- Also, clearance via spending width (even from zero residual).
`r` is an offered clearance level and `u` the one demanded. -/
lemma spare_of_width (hF : Nonempty F) (hk : 0 < κ)
    (hx : F.supports x) (hz : 0 ≤ z) {b} (hb : F.White b) {r u : ℚ}
    (hu : u < r) (hn : 0 ≤ x - r • b)
    (hc : z ≤ XP.cap F κ (x - r • b)) : Spare F κ (x - u • b) z := by
  let t := x - r • b
  have e : x - u • b = t + (r-u) • b := by
    unfold t
    rw [sub_smul, ← add_sub_assoc, sub_add_cancel]
  refine ⟨⟨?_,?_,?_⟩, hz, hc.trans_lt ?_⟩
  · intro c hc
    simp [hx c hc, hb.supports c hc]
  · rw [e]
    exact fun c => add_nonneg (hn c) (mul_nonneg (sub_nonneg.mpr hu.le) (hb.nonneg c))
  · rw [e]
    intro i hi
    obtain ⟨k,hk⟩ := hb.positive i hi
    exact ⟨k,add_pos_of_nonneg_of_pos (hn (i,k)) (mul_pos (sub_pos.mpr hu) hk)⟩
  · rw [e]
    refine mul_lt_mul_of_pos_left ?_ hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu) (sum_pos hF hb))

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
