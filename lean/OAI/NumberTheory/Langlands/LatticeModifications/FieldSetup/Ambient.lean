module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Track
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-! Ambient conditions for ledger exposures. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open Matrix Filter

variable {F : Type} [Field F] [NumberField F]

private theorem on_all {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p in cofinite, ∀ v : AbovePrime F p, P v.val := by
  have hh := (eventually_cofinite.mp h).image FinPlace.p
  filter_upwards [hh.compl_mem_cofinite] with p hp v
  by_contra hn
  exact hp ⟨_, hn, v.property⟩

theorem pristine (S : FieldSetup F) : ∀ᶠ p in cofinite, S.Pristine p := by
  have hr : ∀ᶠ v : FinPlace S.E in cofinite, v.ramIdx ℚ = 1 :=
    FinPlace.almost_every_ramIdx (algebraMap ℚ S.E)
  have hb (g : GL S.Main S.E) : ∀ᶠ v : FinPlace S.E in cofinite,
      Whole (GeneralLinearGroup.map (algebraMap _ v.Comp) g) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    filter_upwards [Place.eventually_iff_finite.mp
      (Place.eventually_algebraMap_mem_ring (g i j))] with v hv
    exact (Place.mem_finite_ring _ _).mp hv
  have hs := (Period.fromAdele S.shear).restricted
  filter_upwards [on_all hr, on_all (hb S.B), on_all (hb S.B⁻¹),
    Subtype.val_injective.tendsto_cofinite hs] with p hp hB hBi hs
  refine ⟨hp, fun v => ?_, (Period.same_iff_lat_eq _ _).mpr hs⟩
  simp [Same, Bv, ← map_inv, hB, hBi]

namespace Ledger
open Tori ArithmeticShtukas.Pulse

lemma played (p : Nat.Primes) : betaU p = β p := by
  have bead0 : bead p 0 = Tilt.pFlat p := by
    apply Subtype.ext
    simp [bead, Tilt.scale_one]
  have hz : (betaU p 0).val = (Coil.beta p).z.val := by
    simp [betaU, beta, bead0, Coil.beta, Tag.z, Tag.standard]
  have hs (k : ℤ) : bead p (k+1) = bead p k ^ p.val := by
    have hm (r : ℚ) (n : ℕ) : Tilt.scale p (r*n) = Tilt.scale p r ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Nat.cast_succ, mul_add, mul_one, Tilt.scale_add, ih, pow_succ]
    apply Subtype.ext
    change Tilt.scale _ (_ ^ (k+1)) = Tilt.scale _ (_ ^ k) ^ p.val
    rw [←hm, zpow_add_one₀ (by exact_mod_cast p.property.ne_zero)]
  have hf (k : ℤ) : Witt.Frame.frob (betaU p k).val = (betaU p (k+1)).val := by
    simp [betaU, beta, hs]
  funext k
  ext
  change _ = (Witt.Frame.frob ^ k) (Coil.beta p).z.val
  induction k using Int.induction_on with
  | zero => simpa using hz
  | succ k ih =>
      rw [←hf, ih, add_comm _ (1:ℤ), zpow_add, zpow_one]
      rfl
  | pred k ih =>
      apply Witt.Frame.frob.injective
      rw [hf, sub_add_cancel, ih]
      let φ : FrameC p ≃+* FrameC p := Witt.Frame.frob
      have he (j : ℤ) : φ * φ ^ (j - 1) = φ ^ j := by
        nth_rw 1 [← zpow_one φ]
        rw [← zpow_add, add_comm, sub_add_cancel]
      rw [← he]
      rfl

lemma FF_ft (p : Nat.Primes) (n : ℤ) (x : (FrameC p)ˣ) :
    (FF ^ n) x = Coil.ft p n x := by
  have add (i j : ℤ) : Coil.ft p (i+j) x = Coil.ft p i (Coil.ft p j x) := by
    ext
    exact Coil.turn_add p i j _
  have one (x) : Coil.ft p 1 x = FF x := by
    rw [Coil.ft, Coil.turn_one]
    rfl
  induction n using Int.induction_on with
  | zero =>
      ext
      rw [zpow_zero]
      exact (Coil.turn_zero p _).symm
  | succ k ih =>
      rw [add_comm _ 1, zpow_add, MulAut.mul_apply, ih, add, one, zpow_one]
  | pred k ih =>
      apply FF.injective
      nth_rw 2 [←one]
      rw [← add, add_comm, sub_add_cancel, ←ih, ← MulAut.mul_apply]
      congr 1
      nth_rw 1 [←zpow_one FF]
      rw [←zpow_add, add_comm, sub_add_cancel]

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
