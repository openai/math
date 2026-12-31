module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Lattice
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique
import Mathlib.Tactic.Linarith

/-!
# Additivity of the infimum of gains

A dyadic argument first gives additivity when one factor is a pencil.
Then use interpolation to deduce full additivity.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData

open Filter Topology _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} {L : Type*} [Field k] [CommRing R] [Algebra k R] [Lattice L]
variable (w : LatticeData k R L)

def cost (u : Rˣ) (A : L) := w.gain (pencil k (u : R)) A

@[expose] public def δ (A B : L) := w.deg (A ⊔ B) - w.deg A

lemma cost_eq (u : Rˣ) (A : L) : w.cost u A = w.δ A (w.perm u A) := by
  rw [cost, gain, act_pencil, δ]

public lemma δ_perm (u : Rˣ) (A B : L) : w.δ (w.perm u A) (w.perm u B) = w.δ A B := by
  rw [δ, ← OrderIso.map_sup, shift, δ]

public lemma δ_lattice (A B C D : L) :
    w.δ (A ⊓ B) (C ⊓ D) + w.δ (A ⊔ B) (C ⊔ D) ≤ w.δ A C + w.δ B D := by
  have h : (A ⊓ B) ⊔ (C ⊓ D) ≤ (A ⊔ C) ⊓ (B ⊔ D) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  unfold δ
  rw [sup_sup_sup_comm A B C]
  linarith [w.mono h, w.modular (A ⊔ C) (B ⊔ D), w.modular A B]

lemma compare (u : Rˣ) (A : L) :
    w.cost u (A ⊓ w.perm u A) + w.cost u (A ⊔ w.perm u A) ≤ w.cost (u^2) A := by
  rw [cost_eq, cost_eq, cost_eq, OrderIso.map_inf, OrderIso.map_sup, pow_two, perm_mul,
    inf_comm (w.perm u A), sup_comm (w.perm u A)]
  apply (w.δ_lattice ..).trans
  simp [δ]

public lemma triangle (A B C : L) : w.δ A C ≤ w.δ A B + w.δ B C := by
  have hu : A ⊔ C ≤ (A ⊔ B) ⊔ (B ⊔ C) := sup_le_sup le_sup_left le_sup_right
  have hl : B ≤ (A ⊔ B) ⊓ (B ⊔ C) := le_inf le_sup_right le_sup_left
  unfold δ
  linarith [w.modular (A ⊔ B) (B ⊔ C), w.mono hu, w.mono hl]

lemma cost_pow (u : Rˣ) (A : L) (n : ℕ) : w.cost (u^n) A ≤ n • w.cost u A := by
  simp_rw [cost_eq]
  induction n with
  | zero => simp [δ]
  | succ n ih =>
    rw [pow_succ, perm_mul, succ_nsmul]
    apply (w.triangle A (w.perm (u ^ n) A) _).trans
    rw [δ_perm]
    exact add_le_add_left ih _


lemma cost_compare (u : Rˣ) (A B : L) (n : ℕ) :
    w.cost (u^n) A ≤ n • w.cost u B + (w.δ A B + w.δ B A) := by
  have h := w.triangle B (w.perm (u^n) B) (w.perm (u^n) A)
  rw [δ_perm, ← cost_eq] at h
  rw [cost_eq]
  linarith [w.triangle A B (w.perm (u^n) A), w.cost_pow u B n]

lemma dyadic (X : System k R) (u : Rˣ) (m : ℕ) (A : L) :
    w.low (X * pencil k (u : R)) + w.low X - 2 * w.gain X A ≤
      w.cost (u ^ (2^m : ℕ)) A / 2^m := by
  induction m generalizing A with
  | zero =>
    rw [pow_zero, pow_zero, pow_one, div_one, cost]
    have h := w.low_le (X * pencil k (u : R)) A
    rw [gain_mul, act_pencil] at h
    linarith [w.gain_lattice X A (w.perm u A), w.gain_perm X u A,
      w.low_le X (A ⊓ w.perm u A)]
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_mul, ← div_div, le_div_iff₀ (by norm_num)]
    set v := u ^ (2^m : ℕ)
    have h := div_le_div_of_nonneg_right (w.compare v A) (by positivity : 0 ≤ (2:ℝ)^m)
    rw [add_div] at h
    linarith [w.gain_lattice X A (w.perm v A), w.gain_perm X v A,
      ih (A ⊓ w.perm v A), ih (A ⊔ w.perm v A)]


public lemma tendsto_pencil (u : Rˣ) (A : L) :
    Tendsto (fun m : ℕ => w.gain (pencil k (↑(u ^ (2^m : ℕ)) : R)) A / 2^m)
      atTop (𝓝 (w.low (pencil k (u : R)))) := by
  have : Nonempty L := ⟨A⟩
  change Tendsto (fun m : ℕ => w.cost (u ^ (2^m : ℕ)) A / 2^m) _ _
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun m => hb.trans_le (by simpa using w.dyadic 1 u m A)
  · intro b hb
    obtain ⟨B, hB : w.cost u _ < _⟩ := exists_lt_of_ciInf_lt hb
    have hp : Tendsto (fun m : ℕ => (2 : ℝ)^m) atTop atTop := by
      have ht : Tendsto (fun m : ℕ => ((2^m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (pow_right_strictMono₀ (by decide)).tendsto_atTop
      simpa using ht
    filter_upwards [hp.eventually (eventually_gt_atTop
      ((w.δ A B + w.δ B A) / (b - w.cost u B)))] with m hm
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (sub_pos.mpr hB)] at hm
    apply (w.cost_compare u A B _).trans_lt
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith


variable [Nonempty L]

lemma low_mul_pencil (X : System k R) (u : Rˣ) :
    w.low (X * pencil k (u : R)) = w.low X + w.low (pencil k (u : R)) := by
  refine le_antisymm ?_ (w.le_low_mul ..)
  set Y := pencil k (u : R)
  suffices (w.low (X * Y) + w.low X - w.low Y) / 2 ≤ w.low X by linarith
  refine w.le_low fun A => ?_
  have h : w.low (X * Y) + w.low X - 2 * w.gain X A ≤ w.low Y :=
    ge_of_tendsto (w.tendsto_pencil u A) (Eventually.of_forall fun m => w.dyadic X u m A)
  linarith

lemma product_bound (X Y : System k R) (u : ℕ → Rˣ)
    (hu : ∀ i, pencil k (u i : R) ≤ Y) (n : ℕ) :
    w.low (X * ∏ i ∈ Finset.range n, pencil k (u i : R)) ≤ w.low X + n • w.low Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, low_mul_pencil, succ_nsmul, ← add_assoc]
    exact add_le_add ih (w.low_mono (hu n))


lemma low_mul_normal (X Y : System k R) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    w.low (X * Y) = w.low X + w.low Y := by
  obtain ⟨d, u, hu, hu'⟩ := w.manyUnits.interpolation X hX
  obtain ⟨e, v, hv, hv'⟩ := w.manyUnits.interpolation Y hY
  refine le_antisymm (ManyUnits.ratio_le (d+e) fun n => ?_) (w.le_low_mul ..)
  apply (w.le_low_pow ..).trans
  rw [mul_pow, smul_add]
  let m := n + (d+e)
  apply (w.low_mono (mul_le_mul'
    (hu' n (Finset.range m) (by rw [Finset.card_range]; dsimp [m]; omega))
    (hv' n (Finset.range m) (by rw [Finset.card_range]; dsimp [m]; omega)))).trans
  apply (w.product_bound _ Y v hv m).trans
  apply add_le_add_left
  simpa only [one_mul, low_one, zero_add] using w.product_bound 1 X u hu m

public theorem low_mul (X Y : System k R) :
    w.low (X * Y) = w.low X + w.low Y := by
  obtain ⟨u, X, hX, rfl⟩ := w.manyUnits.normalize X
  obtain ⟨v, Y, hY, rfl⟩ := w.manyUnits.normalize Y
  rw [mul_mul_mul_comm, mul_assoc, low_single_mul, low_single_mul, low_single_mul,
    low_single_mul, w.low_mul_normal X Y hX hY]
  abel

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData

