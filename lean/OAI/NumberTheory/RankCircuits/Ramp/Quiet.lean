module

public import OAI.NumberTheory.RankCircuits.Ramp.Errand
public import OAI.NumberTheory.RankCircuits.Ramp.Blink

/-!
Scaling the decoded shift error: Arch macro activation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

open MatTrop

/-- Arch precision: beyond pencils. -/
abbrev hushS := QS 1000000000

theorem carried {F : Shape} (hF : Mild gS F)
    (E : EC.Env) (s : ℝˢ) (x : Packet E) (y : Marks E)
    (h : hushS.Mod (markCost E F s x y)) (c : Col) :
    slip E c s x y * colScale c ≼ₐ[hushS.v] markSD s := by
  rcases col_cases c with ⟨k,rfl⟩ | ⟨j,rfl⟩
  · rw [slip_mark,colScale_mark]
    unfold markCost massQuad at h
    trop [entry_le_hvnorm (markLift E x y) k,
      norm_lift F ((markSD s)⁻¹ • markLift E x y)]
  · rw [slip_bit,colScale_bit,mul_comm]
    have e : hmvec (hm bitPlumb) (missing E s x) j =
        slotScale (bitSlot j) * missing E s x j := by
      standardize; rw [Matrix.mulVec_diagonal]; rfl
    trop [missing_entry E s x j]

theorem cost_price_buffer (E : EC.Env) (r : Row) (t s : ℝˢ) (c : Col) :
    rowSD E r t s ^ 2 * (price E r t c * colScale c ^ 2)
      = markSD s ^ 2 * expU 9 := by
  rw [price,div_mul_cancel₀ _ (by trop),rowSD_buffer]

private theorem square_close {n : ℕˢ} {σ : ℝˢ} (small : σ ≺ₐ[hushS.v] (n:ℝˢ)) (_p : 0 < σ)
    {v w : HZMod n} {e : ℝˢ} (h : Wrap (w-v) e) (tiny : e ≺ₐ[hushS.v] σ)
    (b : center v ≼ₐ[hushS.v] σ ∨ center w ≼ₐ[hushS.v] σ) :
    (center w/σ)^2 =ₐ[hushS.v] (center v/σ)^2 := by
  have err : center w - center v = e := by
    rcases b with b|b
    · rw [sub_eq_iff_eq_add]
      apply Wrap.small _ (by trop)
      standardize with h
      simpa only [sub_add_cancel] using h.add (covers_lift v)
    · rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm]
      apply Wrap.small _ (by trop)
      standardize with h
      simpa only [sub_sub_cancel] using (covers_lift w).sub h
  unfold AlmostEq
  rw [sq_sub_sq, ← sub_div,err]
  trop

variable (E : EC.Env) (r : Row) (a : Arm E (rowLevel r)) (F : Shape)

@[internal] def jointHeat (t s : ℝˢ) (x : Packet E) (y : Joint E r) : ℝˢ :=
  markCost E F s x (ifst y) + rowCost E r a t s x (isnd y)

private theorem pair_close {n : ℕˢ} {σ : ℝˢ} (small : σ ≺ₐ[hushS.v] (n:ℝˢ)) (p : 0 < σ)
    {v w : Pair n} {d : ℝˢ} {z : Pair n} {M : ℝˢ}
    (h : Wrap (ifst w - ifst v) (d*center (ifst z)) ∧
      Wrap (isnd w - isnd v) (d*center (isnd z)))
    (tiny : d*radius z ≺ₐ[hushS.v] σ)
    (m : hushS.Mod M) (b : min (pairCost σ v) (pairCost σ w) ≤ M) :
    pairCost σ w =ₐ[hushS.v] pairCost σ v := by
  unfold radius at tiny
  unfold pairCost at *
  have k := square_close small p h.1 (by trop) (by trop)
  have l := square_close small p h.2 (by trop) (by trop)
  trop only [k,l]

theorem quiet_errand
    (hF : Mild gS F)
    {t : ℝˢ} (ht : |t| ≤ clockCap) (s : ℝˢ) (lo : -W ≤ s) (hi : s ≤ 2*W)
    (c : Col) (z : GridM E)
    (size : hushS.Mod (radius (stepLine E r a z)^2 * price E r t c))
    (x : Packet E) (y : Joint E r) :
    let x' := advance (inset r c z) x
    let y' := ferry E r a c z (glow E s x) y
    ∀ M, hushS.Mod M →
      min (jointHeat E r a F t s x y) (jointHeat E r a F t s x' y') ≤ M →
      hushS.Tiny (jointHeat E r a F t s x' y' - jointHeat E r a F t s x y) := by
  intro x' y' M m
  unfold jointHeat
  have eq : markCost E F s x' (ifst y') = markCost E F s x (ifst y) := by
    rw [show ifst y' = ifst y from ferry_mark ..]
    standardize; rfl
  rw [eq,add_sub_add_left_eq_sub]
  intro b
  have p := markCost_nn E F s x (ifst y)
  have cost : hushS.Mod (markCost E F s x (ifst y)) := by
    trop only [p,b,m,rowCost_nn E r a t s x (isnd y),rowCost_nn E r a t s x' (isnd y')]
  have tiny : slip E c s x (ifst y) * radius (stepLine E r a z) ≺ₐ[hushS.v]
      rowSD E r t s := by
    trop only [carried hF E s x (ifst y) cost c, size,cost_price_buffer E r t s c]
  have rb : min (rowCost E r a t s x (isnd y)) (rowCost E r a t s x' (isnd y')) ≤ M := by
    cash only [b,p]
  exact pair_close (σ := rowSD E r t s) (by trop only [rowSD_window E r ht lo hi])
    (by trop) (errand E r a c z s x y) tiny m rb

end OAI.NumberTheory.RankCircuits.Ramp
