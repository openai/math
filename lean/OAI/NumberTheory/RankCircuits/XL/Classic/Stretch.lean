module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Classical Hecke terms on scores. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Real

variable {f : ℍ → ℂ} {a : ℕ → ℂ} {m : ℕ}

theorem score_at_stretch (hm : 0 < m) (z : ℍ) :
    let z' := toReal (Vmat m) • z
    HasSum (fun n => (if m ∣ n then a (n/m) else 0) * (Function.Periodic.qParam 1 z)^n) (f z') ↔
    HasSum (fun n => a n * (Function.Periodic.qParam 1 z')^n) (f z') := by
  have h : Function.Injective (fun n => m*n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hm
  dsimp
  rw [← h.hasSum_iff]
  · apply iff_of_eq
    congr 1
    funext n
    rw [Function.comp_apply, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hm,
      smul_V hm, pow_mul, Function.Periodic.qParam, Function.Periodic.qParam,
      ← Complex.exp_nat_mul]
    ring_nf
  · intro n hn
    rw [ite_eq_right, zero_mul]
    exact fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩

theorem score_stretch (hm : 0 < m) :
    Score (fun z => f (toReal (Vmat m) • z)) (fun n => if m ∣ n then a (n/m) else 0) ↔
      Score f a := by
  constructor
  · intro h z
    have hh := (score_at_stretch hm _ (a := a) (f := f)).mp (h ((toReal (Vmat m))⁻¹ • z))
    simpa only [smul_inv_smul] using hh
  · intro h z
    exact (score_at_stretch hm z).mpr (h _)

theorem score_smul {c : ℂ} (hc : c ≠ 0) :
    Score (c • f) (c • a) ↔ Score f a :=
  ⟨fun h => by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h => h.smul c⟩

theorem score_v (hm : 0 < m) :
    Score (f ∣[(2:ℤ)] Vmat m) (fun n => if m ∣ n then (m : ℂ)*a (n/m) else 0) ↔
      Score f a := by
  rw [← score_stretch hm (f := f),
    ← score_smul (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne') (f := fun z => f (toReal (Vmat m) • z))]
  apply iff_of_eq
  congr 1
  · funext z
    rw [Pi.smul_apply, smul_eq_mul, slash_V hm, show (2:ℤ)-1 = 1 by rfl, zpow_one, mul_comm]
  · funext n
    rw [Pi.smul_apply, smul_eq_mul]
    split <;> simp

theorem v_shift (hm : 0 < m) (i : ℚ) :
    (Bmat m i 1)⁻¹ * Vmat m = Umat (-i / m) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Units.ext
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [val_V hm, Units.val_mul, val_U, val_B (by positivity)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

open scoped Fin.CommRing in
theorem exp_sum (hm : 0 < m) (n : ℕ) :
    ∑ i : Fin m, Complex.exp (2*π*Complex.I*((-i.val / m : ℚ) : ℂ))^n =
      if m ∣ n then (m : ℂ) else 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  calc
    _ = ∑ i : ZMod m, ZMod.stdAddChar (i * -(n : ZMod m)) := by
      refine Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i => ?_
      have hi : ZMod.finEquiv m i = (i.val : ZMod m) :=
        calc _ = ZMod.finEquiv m (i.val : Fin m) := by simp
             _ = _ := map_natCast ..
      dsimp
      have hh := ZMod.stdAddChar_coe (N := m) (i.val * -(n : ℤ))
      push_cast at hh ⊢
      rw [hi, hh, ← Complex.exp_nat_mul]
      ring_nf
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
      simp [ZMod.natCast_eq_zero_iff]

theorem Score.mean (hs : Score f a) (hm : 0 < m) :
    Score (∑ i : Fin m, f ∣[(2:ℤ)] (Bmat m i.val 1)⁻¹) (fun n => a (m*n)) := by
  rw [← score_v hm, SlashAction.sum_slash]
  simp_rw [← SlashAction.slash_mul, v_shift hm]
  convert Score.sum (fun i : Fin m => hs.shift (-i.val / m)) Finset.univ using 1
  funext n
  rw [Finset.sum_apply, ← Finset.mul_sum, exp_sum hm]
  split
  · next h => rw [Nat.mul_div_cancel' h, mul_comm]
  · rw [mul_zero]

/-- Uniform level for a width-descent. -/
theorem un_stretch (N : ℕ) [NeZero N] (hm : 0 < m) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℂ,
      Records N (fun n => if m ∣ n then a (n/m) else 0) → Records K a := by
  obtain ⟨K,hK,d⟩ := exists_deeper N (Vmat m)⁻¹
  refine ⟨K, NeZero.pos _, ?_⟩
  rintro a ⟨g,hg⟩
  let t := Tone.ofGamma g
  let v := ((m : ℂ) • t).slash (Vmat m)⁻¹
  have hi : v.At Γ(K) := ((Tone.at_ofGamma g).smul (m : ℂ)).slash d
  refine ⟨v.form hi, ?_⟩
  rw [Tone.coe_form, ← score_v hm]
  dsimp only [v]
  rw [Tone.val_slash, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one,
    map_smul]
  change Score ((m : ℂ) • (g : ℍ → ℂ)) _
  convert hg.smul m using 1
  funext n
  rw [Pi.smul_apply, smul_eq_mul]
  split <;> simp

end OAI.NumberTheory.RankCircuits.XL.Classic
