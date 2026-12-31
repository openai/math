module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist
import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit

/-!
# Unit congruence in the frame ring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

open Digit Filter _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes}
local notation "R" => FrameC p
local notation "K" => Tilt p (Cp p)
local notation "P" => (p.val : ℝ)

lemma ft_val (n : ℤ) (x : Rˣ) : (ft p n x).val = turn p n x := rfl

lemma ft_zero (x : Rˣ) : ft p 0 x = x :=
  Units.ext (turn_zero _ _)

lemma ft_add (m n : ℤ) (x : Rˣ) :
    ft p (m + n) x = ft p m (ft p n x) :=
  Units.ext (turn_add ..)

lemma pTag_val : (pTag p).z.val = p.val := by simp [pTag]

lemma ft_pTag (k : ℤ) : ft p k (pTag p).z = (pTag p).z :=
  Units.ext (by rw [ft_val, pTag_val, map_natCast])

def near (d : ℝ) : Con Rˣ where
  r x y := x.val - y.val ∈ Fr.ideal p d
  iseqv := by
    constructor
    · intro; rw [sub_self]; exact zero_mem _
    · intro _ _ h; simpa only [neg_sub] using neg_mem h
    · intro _ _ _ h h'; simpa only [sub_add_sub_cancel] using add_mem h h'
  mul' := by
    intro x y z w h h'
    have : (x.val - y.val) * z.val + y.val * (z.val - w.val) ∈ Fr.ideal p d :=
      add_mem (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at this

variable {x y : (FrameC p)ˣ} {d e : ℝ}

lemma near_mono (h : near e x y) (hle : d ≤ e) : near d x y :=
  Frame.ideal_anti (div_le_div_of_nonneg_right hle (logP_pos _).le) h

lemma near_iff : near d x y ↔ x.val - y.val ∈ Fr.ideal p d := .rfl

lemma near_ft_iff (k : ℤ) : near (P^k*d) (ft p k x) (ft p k y) ↔ near d x y := by
  rw [near_iff, ft_val, ft_val, ← map_sub, turn_ideal]; rfl

lemma near_ft_one_iff : near (P*d) (ft p 1 x) (ft p 1 y) ↔ near d x y := by
  simpa only [zpow_one] using (near_ft_iff (x:=x) (y:=y) (d:=d) 1)

lemma near_red (h : near d x y) (hd : 0 < d) :
    Frame.red p K x.val = Frame.red p K y.val := by
  rw [← sub_eq_zero, ← map_sub]
  exact Frame.red_eq_zero (div_pos hd (logP_pos p)) h

lemma near_sep (h : ∀ d, near d x y) : x = y := by
  apply Units.ext
  apply sub_eq_zero.mp
  apply Frame.sep
  intro s
  have hs := near_iff.mp (h (s * logP p))
  rwa [Fr.ideal, mul_div_cancel_right₀ _ (logP_pos p).ne'] at hs

lemma near_complete (a : ℕ → Rˣ)
    (ha : ∀ d, ∃ i, ∀ m n, i ≤ m → i ≤ n → near d (a m) (a n)) :
    ∃ x, ∀ d, ∀ᶠ n in atTop, near d x (a n) := by
  choose i hi using ha
  let b (s : ℝ) := (a (i (s * logP p))).val
  obtain ⟨x,hx⟩ := Frame.complete b (by
    intro s t h
    let m := max (i (t * logP p)) (i (s * logP p))
    have h₁ := hi _ _ m le_rfl (le_max_left ..)
    have h₂ := hi _ m _ (le_max_right ..) le_rfl
    have hh := near_iff.mp <| (near _).trans (near_mono h₁
      (mul_le_mul_of_nonneg_right h (logP_pos p).le)) h₂
    rwa [Fr.ideal, mul_div_cancel_right₀ _ (logP_pos p).ne'] at hh)
  have hu : IsUnit x := Frame.isUnit_of_sub_mem zero_lt_one (hx _) (a _).isUnit
  refine ⟨hu.unit, fun d => ?_⟩
  filter_upwards [eventually_ge_atTop (i d)] with m hm
  refine (near _).trans ?_ (hi _ _ m le_rfl hm)
  have h := hx (d / logP p)
  unfold b at h
  rw [div_mul_cancel₀ _ (logP_pos _).ne'] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
