module

public import OAI.NumberTheory.Langlands.LatticeModifications.BankSpec.Facsimile
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Purity

/-!
# Phase trajectory recursion
-/

public section

namespace OAI.NumberTheory.Langlands

open LatticeModifications FieldSetup Coil Fr Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "P" => (p.val : ℝ)

lemma Fr.Twin.twist {t} {x y : Fr p ι} (h : Twin t x y) (k : ℤ) :
    Twin (P ^ k * t) (twist p k x) (twist p k y) := by
  simp only [twin_iff, twist_apply, ← map_sub, turn_ideal]
  exact twin_iff.mp h

lemma Fr.Mate.twist {t} {x y : Fr p ι} (h : Mate t x y) (k : ℤ) :
    Mate (P ^ k * t) (twist p k x) (twist p k y) := by
  simpa only [Mate, twist_subAt]

lemma Fr.Twin.scalar {t} {x y : (FrameC p)ˣ} (h : near t x y) :
    Twin t (GeneralLinearGroup.scalar ι x) (GeneralLinearGroup.scalar ι y) := by
  rw [Twin, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar]
  exact congrArg _ (Units.ext (Ideal.Quotient.eq.mpr h))

lemma Fr.Twin.reel {D : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {x T : Fr p ι} (h : Twin (t / P ^ D) (x * T) (Coil.twist p (-D) x))
    (m : ℤ) :
    ∃ y : ℕ → Fr p ι,
      (∀ n : ℕ, y (n+1) = y n * Coil.twist p (m-n*D) T) ∧
      ∀ n : ℕ, Twin (P^(m-n*D) * t) (y n) (Coil.twist p (m-n*D) x) := by
  let y : ℕ → Fr p ι := Nat.rec (Coil.twist p m x)
    (fun n z => z * Coil.twist p (m-n*D) T)
  refine ⟨y, fun _ => rfl, fun n => ?_⟩
  have hp : 1 < P := by exact_mod_cast p.property.one_lt
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact Twin.refl _
  | succ n ih =>
    rw [show m - (n.succ : ℤ) * D = (m-n*D) + (-D) by push_cast; ring,
      zpow_add₀ (by positivity), zpow_neg, zpow_natCast, mul_assoc, ← div_eq_inv_mul,
      twist_add]
    have g := h.twist (m-n*D)
    rw [map_mul] at g
    exact ((ih.mono (mul_le_mul_of_nonneg_left
      (div_le_self ht (one_le_pow₀ hp.le)) (by positivity))).mul (Twin.refl _)).trans g

namespace LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

structure Loom (l : S.Scope p) (D : ℕ) : Prop where
  fixed (b) : twist p (-D) (l.splitBasis b) = l.splitBasis b
  integral (b t) : Mate t (l.splitBasis b) 1

variable {l : S.Scope p} {D : ℕ} {a : S.QuakeShape} {s : Bool}
  {X : l.Plate a s} {d : S.Dial} {T : ℝ}

lemma Plate.reel
    (hl : l.Loom D) (hd : d.Sorted p a s)
    (hv : Vapor d X.z T)
    {b : Option S.clock.Aux} (u : ℝ) (m : ℤ)
    {x Z : S.Bank b (FrameC p)}
    (h : BankSpec.Facsimile D (T * Real.exp (-u)) x Z) :
    ∃ y : ℕ → Fr p (S.Idx b),
      (∀ n : ℕ, y (n+1) = y n * twist p (m-n*D) ((S.rack b).fill Z)) ∧
      ∀ n : ℕ, Mate (P^(m-n*D) * (T * Real.exp (-u))) (X.take d u (m-n*D) x) (y n) := by
  have hp : 1 < P := by exact_mod_cast p.property.one_lt
  let t := T * Real.exp (-u)
  have ht : 0 ≤ t := mul_nonneg hv.pos.le (by positivity)
  let c := GeneralLinearGroup.scalar (S.Idx b) (amplitude d X.z b u)
  let c₀ := GeneralLinearGroup.scalar (S.Idx b) ((pTag p).z ^ d.swing b p u)
  have hc : Twin t c c₀ := Twin.scalar (amplitude_pure hd hv _ _)
  have h₀ : twist p (-D) c₀ = c₀ := by
    unfold c₀; rw [twist_scalar, map_zpow, ft_pTag]
  have h₁ : Twin (t / P ^ D) c (twist p (-D) c) := by
    refine (hc.mono (div_le_self ht (one_le_pow₀ hp.le))).trans ?_
    have e := hc.symm.twist (-D)
    rwa [h₀, zpow_neg, zpow_natCast, ← div_eq_inv_mul] at e
  let g := Fr.rat (X.ref b) * c * (l.splitBasis b)⁻¹
  have hg : Twin (t / P ^ D) g (twist p (-D) g) := by
    unfold g
    rw [map_mul,map_mul,twist_rat,map_inv,hl.fixed]
    exact ((Twin.refl _).mul h₁).mul (Twin.refl _)
  obtain ⟨z,hz,hh⟩ := h.stage (S.rack b) hg
  obtain ⟨y,hrec,hy⟩ := Twin.reel ht hh m
  have hpose : Mate t (X.pose d u x) z := ((hl.integral _ t).unit _).trans hz
  exact ⟨y,hrec,fun n => (hpose.twist _).trans (hy n).mate.symm⟩

end LatticeModifications.FieldSetup.Scope
end OAI.NumberTheory.Langlands
