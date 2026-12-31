module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieWeight
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Ledger

/-!
# A banquet of tied bids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open Filter AG Wall Insertion Canteen

variable {R : Roster} {S : Shape R} {Z J C : Type*}
    (D : Till S Z) (F : Forge Z J C)
    (M : D.Horizon)
    [Fintype J] [LinearOrder J] [Fintype C] [LinearOrder C] [Nonempty C]
    {d : ℕ} (σ κ : ℝ)

/-- Keep only the chunks supporting ties. The knot definition
pads this subset to the dimension count. This makes the class
independent of knot. Use the apex and the *amount* of discount.
Unlike coupons we don't need positivity for the discounted class. -/
def apex (k : Knot J C d) : Z → ℝ :=
  ∑ j ∈ k.keep, F.bid j

def cutPrice (k : Knot J C d) : Z → ℝ :=
  fun z => max 0 (κ - (F.grid z).penalty k.colors)

def ticket (i : D.Stage) (k : Knot J C d) : Ticket (D.farm i) where
  D := D.fee i (cutPrice F κ k)
  fee := D.fee i (apex F k)
  net := ((d : ℝ) * σ) • M i - D.fc i (apex F k)

structure Buffet (i : D.Stage) (d : ℕ) : Prop where
  eff (k : Knot J C d) : VDivR.Eff (ticket D F M σ κ i k).D
  cash (k : Knot J C d) : RealCoeff.Rational (ticket D F M σ κ i k).fee
  weak (k : Knot J C d) : (ticket D F M σ κ i k).net ∈ (D.farm i).special.gd.weak
  apex (k : Knot J C d) : D.Fits i (apex F k) (ticket D F M σ κ i k).fee
  discount (k : Knot J C d) : D.Fits i (cutPrice F κ k) (ticket D F M σ κ i k).D
  pay (c : (D.farm i).Crop) : c.Detailed → c.dim = d →
    D.money * κ * c.gross (M i) ≤ ∑ k : Knot J C d, (ticket D F M σ κ i k).cash c

lemma ticket_bill (i : D.Stage) (k : Knot J C d) :
    (ticket D F M σ κ i k).net + (D.farm i).cl (ticket D F M σ κ i k).fee =
      ((d : ℝ) * σ) • M i :=
  sub_add_cancel _ (D.fc i _)

variable {D F M σ κ} {L : J → D.Horizon} {τ : ℝ}

private lemma paid_cutPrice (forge : F.Good D L τ) (good : D.Good)
    (cash : Till.Cash κ) (k : Knot J C d) :
    D.Paid (cutPrice F κ k) := by
  let A := k.colors
  have pen : D.Paid (fun z => (F.grid z).penalty A) := by
    have eq : (fun z => (F.grid z).penalty A) =
        ∑ j ∈ tied A, ((A j).card : ℝ)⁻¹ • (∑ i ∈ A j, (F.cost j i - F.bid j)) := by
      ext z
      simp only [Grid.penalty, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        ← div_eq_inv_mul]
      rfl
    rw [eq]
    exact Till.paid_sum fun j _ =>
      (Till.paid_sum fun i _ =>
        (forge.etch j i).paid.sub (forge.bid good j).paid).smul (.inv (.nat _))
  exact Till.paid_zero.sup ((good.paid_const cash).sub pen) good

private lemma profit {i : D.Stage} {c : (D.farm i).Crop} (hc : c.Honest) (hd : c.dim = d)
    (cnt : F.Counts D L i c)
    (total : ∑ j, L j = M)
    (part : ∀ k : Knot J C d, ∑ j ∈ k.keep, L j = ((d : ℝ) * σ) • M)
    (reg : ∀ z, (F.grid z).Regular d τ)
    (pos : 0 < D.money) (nn : 0 ≤ κ)
    (disc : ∀ k : Knot J C d, D.Fits i (cutPrice F κ k) (ticket D F M σ κ i k).D)
    (weak : ∀ k : Knot J C d, (ticket D F M σ κ i k).net ∈ (D.farm i).special.gd.weak) :
    D.money * κ * c.gross (M i) ≤ ∑ k : Knot J C d, (ticket D F M σ κ i k).cash c := by
  have eq : c.gross (M i) = c.gross (F.weight D L i) := by
    rw [← hc.gross_add_cl (F.weight D L i) (D.fee i (∑ j, F.bid j)),
      Forge.weight, total, Till.fc_def, sub_add_cancel]
  unfold Ticket.cash
  rw [eq, Farm.Crop.gross, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  have term (k : Knot J C d) :
      0 ≤ (c.row r).eval (ticket D F M σ κ i k).D *
        c.load (ticket D F M σ κ i k).net r := by
    rw [disc]
    exact mul_nonneg (mul_nonneg pos.le (le_max_left ..))
      (hc.load_nonneg (Farm.mild_of_weak (weak k) _))
  by_cases hn : c.load (F.weight D L i) r = 0
  · rw [hn, mul_zero]; exact Finset.sum_nonneg fun k _ => term k
  let z := D.look i (c.row r)
  have a := (reg z).zero
  let k : Knot J C d :=
    ⟨_, a.sorted.chamber a.card_le (hd.ge.trans (cnt.detect r hn))⟩
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => term k) (Finset.mem_univ k))
  have price : cutPrice F κ k z = κ := by
    change max 0 (κ - (F.grid z).penalty ((F.grid z).close 0)) = _
    rw [Grid.penalty_zero, sub_zero, max_eq_right nn]
  rw [cnt.trim r k.keep k.tied_keep, part, disc, price]
  exact le_rfl

lemma buffet
    (forge : F.Good D (fun _ => σ • M) τ) (good : D.Good)
    (reg : ∀ z, (F.grid z).Regular d τ)
    (unit : Fintype.card J * σ = 1) (dim : d ≤ Fintype.card J)
    (nn : 0 ≤ κ) (cash : Till.Cash κ) :
    ∀ᶠ i in D.filter, Buffet D F M σ κ i d := by
  have total : ∑ _j : J, (σ • M) = M := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, unit, one_smul]
  have part (k : Knot J C d) : ∑ _j ∈ k.keep, (σ • M) = ((d : ℝ) * σ) • M := by
    rw [Finset.sum_const, k.card_keep dim, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have gold (k : Knot J C d) : D.Gold (((d : ℝ) * σ) • M) (apex F k) := by
    rw [← part k]
    exact forge.subgold good k.keep
  filter_upwards [forge.counts good, good.fine,
    eventually_all.mpr (fun k => (gold k).paid.fee good),
    eventually_all.mpr (fun k => (gold k).global good),
    eventually_all.mpr (fun k : Knot J C d => (paid_cutPrice forge good cash k).ev)]
    with i cnt fine fees weak cut
  refine ⟨fun k => (cut k).eff fine good.money_pos.le (fun _ => le_max_left ..),
    fun k => (fees k).1, weak, fun k => (fees k).2, fun k => ((cut k).fee fine).2, ?_⟩
  exact fun c hc hd => profit hc.toHonest hd (cnt c hc) total part reg good.money_pos nn
    (fun k => ((cut k).fee fine).2) weak

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
