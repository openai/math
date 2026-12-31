module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Overtones
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori Coil
variable {p : Nat.Primes}

private lemma ft_swap (i j : ℤ) (x) : ft p i (ft p j x) = ft p j (ft p i x) := by
  rw [← ft_add, ← ft_add, add_comm]

private lemma tail_ft (t : StringTag p) (k : ℤ) :
    tail (ft p k t.z) = ft p k (tail t.z) := by
  obtain ⟨d,hd,h⟩ := mist_tag t
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have e : 0 < (p.val : ℝ)^k * d := by positivity
  have h' := (near_ft_iff k).mpr (mist_iff.mp h)
  rw [ft_pTag, ← mist_iff] at h'
  refine (tail_normal h' e).unique ⟨?_,?_⟩
  · nth_rw 1 [(normal_tag t).lang]
    rw [map_mul, map_div, ft_pTag, ft_swap k]
  · have u := (near_ft_iff k).mpr (tail_near h hd)
    rw [map_one] at u
    rw [near_red u e]
    simp

open Digit

private lemma trim_near {d} {x y : (FrameC p)ˣ} :
    trim d x = trim d y ↔ near (d * logP p) x y := by
  rw [trim_iff, near_iff, Fr.ideal, mul_div_cancel_right₀ _ (logP_pos _).ne']

private lemma pale_mist {d} {x : (FrameC p)ˣ} :
    pale d x ↔ Mist x (d * logP p) := by
  rw [pale, trim_near, near_iff, pu_val, Mist]

lemma tuned (p : Nat.Primes) : Tuned p := by
  intro d hd x hx
  rw [pale_mist] at hx
  have e := mul_pos hd (logP_pos p)
  exact ⟨tail_normal hx e, trim_near.mpr (tail_near hx e)⟩

lemma calibrated (p : Nat.Primes) : Calibrated p where
  add_one := load_add_one (normal_tag _)
  turn k n := by
    rw [load_turn, load, load, map_mul, map_zpow, ft_pTag, tail_ft, ft_swap k n]
  played := played p
  FF_beta n := FF_ft ..
  red_beta := pale.red zero_lt_one (pale_mist.mpr (by rw [one_mul]; exact mist_beta))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
