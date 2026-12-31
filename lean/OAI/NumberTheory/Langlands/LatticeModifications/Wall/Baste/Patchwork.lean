module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
public import OAI.NumberTheory.Langlands.LatticeModifications.Snip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weft

/-!
# Filling the unary canvas

Wax one hierarchy. This fixes a depth multiple reached at a terminal
node at every hit of the canvas. After that, we can make arbitrarily
thin chunks and set a suitable safety scale. Only then is the currency
unit for the actual trial chosen.

In particular the well cap can be chosen to live within the terminal
depth, yet dwarf the bids of any small set of chunks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Baste

open Insertion Filter Topology

variable {X : Type*} {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
  (b : Baste I) (w : Bean X Unit I)

structure Snug (u ρ : ℝ) : Prop where
  setup : w.Law ∧ ∃ P s, b.Sound w s ∧ b.Trial w P u
  cT (v i) : Till.Cash (b.c.T v i)
  cδ : Till.Cash b.c.δ
  cκ : Till.Cash b.κ
  cρ : Till.Cash ρ
  cap : ρ ≤ 1
  small : 2 * b.κ * (b.c.d + 1) ≤ b.c.τ
  safety : 2 * b.κ ≤ ρ / 4
  thin : b.c.d * b.c.σ ≤ ρ / 4

def Reaches (u depth : ℝ) : Prop :=
  ∀ x, b.Hit w u x → ∃ n, w.F.dim n = 0 ∧ depth * u ≤ w.reach x n

variable {b w} {P s u ρ : ℝ}

lemma Sound.reaches (h : b.Sound w s) (hw : w.Law) (ht : b.Trial w P u)
    {d : ℝ} (hd : ∀ i, d ≤ P * b.c.T () i) : b.Reaches w u d := by
  intro x hit
  have test := h.test hw ht x

  obtain ⟨n, hn, ready, _⟩ := test.forest.maximal (test.full hit)
  exact ⟨n, hn, (mul_le_mul_of_nonneg_right (hd _) ht.money.le).trans (ready ())⟩

private lemma chunks (d : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, d * (↑(Fintype.card (Fin (n+1))) : ℝ)⁻¹ ≤ x := by
  obtain ⟨n, h⟩ := exists_nat_gt ((d : ℝ) / x)
  refine ⟨n, ?_⟩
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hx]
  exact (h.trans (lt_add_one _)).le

theorem choose_snug (hw : w.Law) (hP : w.K ^ 2 < P) (spread : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → Till.Cash ρ →
      ∀ η : ℝ, 0 < η → ∃ b : Baste I, b.Sound w spread ∧ b.c.d * b.c.σ ≤ η ∧
      ∀ᶠ u in 𝓝[>] 0, b.Trial w P u ∧ b.Snug w u ρ ∧ b.Reaches w u d := by
  obtain ⟨g, hg⟩ := w.choose_weft Unit hw.big hP spread one_pos
  have hP0 := (sq_nonneg _).trans_lt hP
  refine ⟨P * (4 * g.ε), mul_pos hP0 (mul_pos (by norm_num) hg.pos), ?_⟩
  intro ρ hρ hρ1 cash η hη
  obtain ⟨n, hn⟩ := chunks w.F.r (show 0 < min (ρ / 4) η by positivity)
  let σ := (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
  let label : I ≃ Unit × I := (Equiv.punitProd I).symm
  obtain ⟨δ, τ, small, cδ, hτ⟩ :=
    Weft.cut hg.pos (Fin (n + 1)) label w.F.r (show 0 < σ by unfold σ; positivity)
  obtain ⟨κ, hκ, cκ, hs, hs'⟩ := Till.exists_cash_scale
    (P := fun κ => 2 * κ * (w.F.r + 1) ≤ τ ∧ 2 * κ ≤ ρ / 4)
    (eventually_and.mpr ⟨Weft.eventually_le (by simpa), Weft.eventually_le (by simpa)⟩)

  let b : Baste I := ⟨n, g.canvas _ label w.F.r σ δ τ, κ⟩
  have hb : b.Sound w spread :=
    ⟨fun _ => rfl, rfl, hκ, rfl, small, hg.upper (), hg.drop () ()⟩
  refine ⟨b, hb, le_trans hn (min_le_right ..), ?_⟩
  filter_upwards [hg.trial] with u t
  exact ⟨t, ⟨⟨hw, _, _, hb, t⟩, hg.cash, cδ, cκ, cash, hρ1, hs, hs', le_trans hn (min_le_left ..)⟩,
    hb.reaches hw t (fun i => mul_le_mul_of_nonneg_left (hg.hier.large () i) hP0.le)⟩

variable {Z : Type*}

def forge (b : Baste I) (w : Bean X Unit I) (u : ℝ) (π : Z → X) : Forge Z b.J I :=
  ⟨fun z => b.grid w u (π z)⟩

namespace Snug

variable (h : b.Snug w u ρ)
include h

section
omit [Nonempty I]

lemma σ_pos : 0 < b.c.σ := by
  obtain ⟨_, _, s, _⟩ := h.setup.2
  exact s.small.sigma

lemma σ_total : (Fintype.card b.J : ℝ) * b.c.σ = 1 := by
  obtain ⟨_, _, s, _⟩ := h.setup.2
  rw [s.σ_eq]
  exact mul_inv_cancel₀ (by positivity)

lemma κ_pos : 0 < b.κ := by
  obtain ⟨_, _, s, _⟩ := h.setup.2
  exact s.κ_pos

lemma ρ_pos : 0 < ρ := by linarith [h.κ_pos, h.safety]
end

lemma regular (x : X) : (b.grid w u x).Regular b.c.d b.c.τ := by
  obtain ⟨_, _, s, t⟩ := h.setup.2
  exact (s.test h.setup.1 t x).regular 0

lemma bid_bounds (x : X) (j : b.J) :
    (b.grid w u x).bid j ∈ Set.Icc (-b.c.σ) 0 := by
  obtain ⟨hw, _, _, s, t⟩ := h.setup
  constructor
  · obtain ⟨i, hi⟩ := (b.grid w u x).best j
    rw [← hi, s.cost, ← mul_neg_one b.c.σ]

    apply le_add_of_le_of_nonneg _
      (mul_nonneg s.small.step_nonneg (by positivity))
    apply mul_le_mul_of_nonneg_left _ h.σ_pos.le
    linarith [s.upper i, div_nonneg (hw.values x () i) t.money.le]
  · obtain ⟨i, hi⟩ := hw.unit x
    have hy : y w u x () i = 0 := by simp [y, hi]
    refine ((s.test hw t x).bid_low 0 () hy j).trans ?_
    exact mul_nonpos_of_nonneg_of_nonpos h.σ_pos.le
      (sub_nonpos.mpr (div_nonneg (t.hier.pos () i).le (by norm_num)))

lemma forge_good {R : Roster} {S : Shape R} {D : Till S Z} {π : Z → X} {M : D.Horizon}
    (g : D.Good) (e : w.Etched D π u (fun _ => M)) :
    (b.forge w u π).Good D (fun _ => b.c.σ • M) b.c.τ := by
  have mix : Bean.Mix (fun (_ _ : Unit) => 1) :=
    ⟨fun _ _ => Till.Cash.one, fun _ _ => zero_le_one, by simp⟩
  have E : b.forge w u π = w.forge π b.c (fun _ _ => 1) u 0 := by
    have eb : w.blend (fun (_ _ : Unit) => 1) u = y w u := by
      ext
      simp [Bean.blend, y]
    unfold Bean.forge
    rw [eb]
    rfl
  obtain ⟨hw, _, _, s, t⟩ := h.setup
  rw [E]
  have cσ : Till.Cash b.c.σ := by rw [s.σ_eq]; exact (Till.Cash.nat _).inv
  exact e.forge_zero g mix hw s.small t h.cT cσ h.cδ (by simp)

end Snug
end Baste
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
## Piecing together a unary coupon

Using a pawn price as a cap. If the pawn is dichotomous at hits,
over all the coupons there is at most one nonflat tip. And if a tip
is nonflat, the pawn cap is at its maximum value, and *every* coupon
is charging the raw price as its apex. Thus there is a common target
to charge.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Baste

open Insertion Filter

variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]

structure Run (b : Baste I) (X Z : Type*) where
  w : Bean X Unit I
  π : Z → X
  u : ℝ
  cap : Z → ℝ
  ρ : ℝ

namespace Run

variable {X Z : Type*} {b : Baste I} (r : b.Run X Z)

def forge := b.forge r.w r.u r.π

def ped : Z → ℝ := fun _ => r.ρ / 2

def coupon (k : b.knot) : r.forge.Coupon := r.forge.snip b.κ k r.ped r.cap

def bill := ∑ j, r.forge.bid j

def top := r.ped + r.bill

variable {R : Roster} {S : Shape R}

structure Good (D : Till S Z) (M B : D.Horizon) : Prop where
  snug : b.Snug r.w r.u r.ρ
  nonneg (z) : 0 ≤ r.cap z
  pawns (z) : b.Hit r.w r.u (r.π z) → 0 < r.cap z → r.cap z = r.ρ
  till : D.Good
  money : D.money = r.u
  etched : r.w.Etched D r.π r.u (fun _ => M)
  gold : D.Gold B r.cap
  dom (x : ℝ) : 0 ≤ x → x ≤ b.c.d * b.c.σ →
    ∀ᶠ i in D.filter, B i - x • M i ∈ (D.farm i).special.gd.weak

namespace Good

variable {r} {D : Till S Z} {M B : D.Horizon}
  (h : r.Good D M B)

include h

lemma forge : r.forge.Good D (fun _ => b.c.σ • M) b.c.τ :=
  h.snug.forge_good h.till h.etched

lemma total : ∑ _j : b.J, b.c.σ • M = M := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    h.snug.σ_total, one_smul]

lemma bill : D.Gold M r.bill := by
  rw [← h.total]
  exact Till.gold_sum (fun j _ => h.forge.bid h.till j)

lemma tot_bounds (s : Finset b.J) (z : Z) :
    (∑ j ∈ s, r.forge.bid j) z ∈ Set.Icc (-(s.card * b.c.σ)) 0 := by
  rw [Finset.sum_apply]
  refine ⟨?_, Finset.sum_nonpos (fun j _ => (h.snug.bid_bounds (r.π z) j).2)⟩
  calc
    _ = ∑ _j ∈ s, -b.c.σ := by rw [Finset.sum_const, nsmul_eq_mul, mul_neg]
    _ ≤ _ := Finset.sum_le_sum fun j _ => (h.snug.bid_bounds (r.π z) j).1

lemma bill_bounds (z : Z) : r.bill z ∈ Set.Icc (-1) 0 := by
  have := h.tot_bounds Finset.univ z
  rw [Finset.card_univ, h.snug.σ_total] at this
  exact this

lemma ped : D.Paid r.ped :=
  h.till.paid_const (h.snug.cρ.div ⟨2, by norm_num⟩)

lemma top : D.Paid r.top := h.ped.add h.bill.paid

lemma top_bounds (z : Z) : r.top z ∈ Set.Icc (-1) (r.ρ / 2) := by
  obtain ⟨hl, hu⟩ := h.bill_bounds z
  exact ⟨le_add_of_nonneg_of_le (div_nonneg h.snug.ρ_pos.le (by norm_num)) hl,
    add_le_of_nonpos_right hu⟩

lemma small_keep (k : b.knot) : k.keep.card * b.c.σ ≤ b.c.d * b.c.σ :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast k.card_keep_le) h.snug.σ_pos.le

lemma coupon (k : b.knot) : (r.coupon k).Good D (fun _ => b.c.σ • M) B := by
  refine Forge.snip_good h.till h.forge h.snug.κ_pos.le h.snug.cκ h.snug.small
    (fun z => h.snug.regular (r.π z)) ?_ h.gold
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  apply Till.gold_of h.ped
  have nn := h.snug.σ_pos.le
  filter_upwards [h.dom _ (by positivity) (h.small_keep k), h.till.fine] with i hd hi
  have : D.fc i r.ped = 0 := hi.fc_const _
  rw [this, sub_zero]
  exact hd

lemma raw (k : b.knot) (z : Z) : (r.coupon k).raw z ∈ Set.Icc (2 * b.κ) r.ρ := by
  obtain ⟨hl, hu⟩ := h.tot_bounds k.keep z
  change r.ρ / 2 + (∑ j ∈ k.keep, r.forge.bid j) z ∈ _
  have := (h.small_keep k).trans h.snug.thin
  constructor
  · linarith [h.snug.safety]
  · linarith [h.snug.ρ_pos]

lemma bounds (k : b.knot) (z : Z) :
    (r.coupon k).apex z ∈ Set.Icc 0 (r.cap z) ∧
    (r.coupon k).tip.shallow z ∈ Set.Icc 0 (r.cap z) ∧
    (r.coupon k).tip.deep z ∈ Set.Icc 0 (r.cap z) :=
  Forge.snip_bounds h.snug.κ_pos.le (h.nonneg z) (h.raw k z).1

lemma regular (z : Z) : (r.forge.grid z).Regular b.c.d b.c.τ :=
  h.snug.regular _

lemma active {z : Z} {k : b.knot} (ha : ¬ ((r.coupon k).site z).Flat) :
    k.colors = (r.forge.grid z).close b.c.τ ∧ r.cap z = r.ρ := by
  obtain ⟨hk, ht⟩ := Forge.snip_active h.snug.κ_pos.le h.snug.small (h.regular z) ha
  have full : b.Hit r.w r.u (r.π z) := Baste.hit hk
  exact ⟨hk, h.pawns z full ((sub_nonneg.mpr (h.raw k z).1).trans_lt ht)⟩

lemma share {z : Z} (hz : r.cap z = r.ρ) (k : b.knot) :
    r.top z - (r.coupon k).apex z =
      ∑ j ∈ k.paid, (b.grid r.w r.u (r.π z)).bid j := by
  have e : (r.coupon k).apex z = (r.coupon k).raw z :=
    min_eq_right ((h.raw k z).2.trans_eq hz.symm)
  rw [e]
  change r.ped z + (∑ j, r.forge.bid j) z - (r.ped z + (∑ j ∈ k.keep, r.forge.bid j) z) = _
  rw [← k.keep.sum_add_sum_compl, Pi.add_apply, ← add_assoc, add_sub_cancel_left, Finset.sum_apply]
  rfl

lemma charge (z : Z) (hc : b.c.d ≤ ties ((r.forge.grid z).close 0)) :
    b.Hit r.w r.u (r.π z) ∧ (r.cap z = r.ρ → ∃ k, (r.coupon k).Eligible z) := by
  have hr := h.regular z
  let k : b.knot := ⟨_, hr.zero.sorted.chamber hr.zero.card_le hc⟩
  have e : k.colors = (r.forge.grid z).close 0 := rfl
  constructor
  · apply Baste.hit (k := k)
    have hp := mul_pos (by norm_num : (0 : ℝ) < 2) h.snug.κ_pos
    exact Knot.lock hr h.snug.small
      ((r.forge.grid z).penalty_zero.le.trans hp.le)
      (hp.trans_le (Knot.selector_wins le_rfl e))
  · intro hz
    exact ⟨k, Forge.snip_eligible h.snug.κ_pos e ((h.raw k z).2.trans_eq hz.symm)⟩

end Good
end Run
end Baste
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
