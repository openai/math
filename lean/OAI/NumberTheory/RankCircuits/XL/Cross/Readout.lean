module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Jump
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}

def readout (k : KA) (x y : P) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  (Symb.value _ (ig k) x y).comp SymH.val

theorem readout_apply (k : KA) (x y : P) (s : SymH p t) :
    readout k x y s = s.val (ig k) x y := rfl

theorem readout_shift (k u : KA) (x y : P) (s : SymH p t) :
    readout (k * u) x y s = readout k x y (ig u • s) := by
  rw [readout_apply, readout_apply, SymH.val_shift, Sect.shift_apply, map_mul]

def quarter : Divs p →ₗ[ℤ_[p]] Divs p :=
  Ring.inverse (4 : ℤ_[p]) • LinearMap.id

theorem quarter_four (hp : 3 ≤ p.val) (b : Divs p) :
    quarter ((4 : ℤ) • b) = b := by
  have hu : IsUnit (2 : ℤ_[p]) := by
    have h : ¬p.val ∣ 2 := fun d => (not_le_of_gt (show 2 < p.val from hp))
      (Nat.le_of_dvd (by decide) d)
    simpa using (padic_isUnit_natCast p 2).mpr h
  have h4 : IsUnit (4 : ℤ_[p]) := by rw [show (4 : ℤ_[p]) = 2^2 by norm_num]; exact hu.pow _
  change Ring.inverse (4 : ℤ_[p]) • ((4 : ℤ) • b) = b
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_ofNat, ← mul_smul,
    Ring.inverse_mul_cancel _ h4, one_smul]

variable (r : Primes)

/-- Normalized jump. -/
def jumpN (k : KA) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  quarter.comp ((jump r _ k).comp SymH.val)

theorem jumpN_apply (k : KA) (s : SymH p t) :
    jumpN r k s = quarter (jump r ℤ_[p] k s.val) := rfl

theorem jumpN_shift (k : KA) {u : KA} (h : ig u ∈ gray r) (s : SymH p t) :
    jumpN r (k * u) s = jumpN r k (ig u • s) := by
  rw [jumpN_apply, jumpN_apply, jump_shift _ _ _ h, SymH.val_shift]

theorem jumpN_central {u : KA} (h : u ∈ Subgroup.center KA) (k : KA) (s : SymH p t) :
    jumpN r (u * k) s = jumpN r k s := by
  have z := (ig_mem_center u).mpr h
  rw [← Subgroup.mem_center_iff.mp h k, jumpN_shift _ _ (center_gray _ z), s.centered _ z]

theorem jumpN_blue {k : KA} {s : SymH p t} (h : jumpN r k s ≠ 0) :
    Blue r (ig k) o₀ ∧ Blue r (ig k) ∞ := by
  apply jump_blue r ℤ_[p] (s := s.val)
  intro e
  apply h
  rw [jumpN_apply, e, map_zero]

theorem jumpN_expansion (hp : 3 ≤ p.val) (s : SymH p t)
    (k : KA) {x y : P} (hx : Red r (ig k) x) (hy : Red r (ig k) y) :
    Totals (fun γ : SG => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ •
          jumpN r (sgK γ * k) s)
      (readout k x y s) :=
  ((jump_expansion r ℤ_[p] s.val k hx hy).map quarter).via
    (fun _ => map_zsmul ..) (quarter_four hp _)

/-! ## Clipping invariance -/

variable {B : ℕ} {s : SymH p t} {k l : KA}

def TailSph (B : ℕ) (s : SymH p t) : Prop :=
  ∀ q : Primes, B < q.val → Sph q s

theorem TailSph.stable (hs : TailSph B s)
    (u : KA) (hu : ∀ q : Primes, q.val ≤ B → u q = 1) :
    ig u • s = s := by
  let L : Level := fun q => if q.val ≤ B then ⊥ else ⊤
  have h : Fixed L s := by
    intro q
    dsimp only [L]
    split
    · intro a ha
      rw [Subgroup.mem_bot.mp ha, map_one, one_smul]
    · exact hs q (by omega)
  apply h.eq_ig
  rw [Level.mem_ka]
  intro q
  dsimp only [L]
  split
  · exact Subgroup.mem_bot.mpr (hu _ ‹_›)
  · exact Subgroup.mem_top _

private theorem agree_small
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) :
    ∃ u : KA, (∀ q : Primes, q.val ≤ B → u q = 1) ∧ k = l * u := by
  refine ⟨l⁻¹ * k, fun q hq => ?_, by simp⟩
  have h := e q hq
  rw [evG_ig, evG_ig] at h
  rw [Pi.mul_apply, Pi.inv_apply, kin_injective q h, inv_mul_cancel]

theorem readout_congr (hs : TailSph B s)
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) (x y : P) :
    readout k x y s = readout l x y s := by
  obtain ⟨u, hu, rfl⟩ := agree_small e
  rw [readout_shift, hs.stable u hu]

theorem jumpN_congr (hr : r.val ≤ B) (hs : TailSph B s)
    (e : ∀ q : Primes, q.val ≤ B → evG q (ig k) = evG q (ig l)) :
    jumpN r k s = jumpN r l s := by
  obtain ⟨u, hu, rfl⟩ := agree_small e
  rw [jumpN_shift, hs.stable u hu]
  exact mem_gray_one _ (by rw [evG_ig, hu r hr, map_one])

end OAI.NumberTheory.RankCircuits.XL.Cross
