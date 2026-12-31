module

public import OAI.NumberTheory.Langlands.PeriodPair
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.ArithmeticGeometry.Langlands.FF.DVR

/-!
# The fundamental sequence

Clearing denominators in the FF results gives surjectivity of φ - 1
and comparison of the two versions of the affine ring, hence Fontaine's
fundamental sequence and (under FF.ExtensionTheory) the extension
property of the period pair.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands.FF

variable [Theory] [Theta] [TLaws] [PeriodRings]
    {p : ℕ} [Fact p.Prime]

local notation "A" => Bt p (Cp p) Region.allPlus
local notation "u" => BCris.t p
local notation "f" => BCris.ofPlus p
local notation "φ" => BCris.phi p
local notation "Φ" => B.frob p (Tilt p (Cp p))

section
variable [PeriodRingModel] [PeriodRealization]

private theorem diff {n : ℕ} {a b : A} {x y : BCris p}
    (ha : f a = u ^ n * x) (hb : f b = u ^ n * y) :
    Φ a - p ^ n * a = p ^ n * b ↔ φ x - x = y := by
  have hu : IsUnit ((p : BCris p) ^ n * u ^ n) :=
    ((p_unit ..).pow _).mul ((BCris.isUnit_t p).pow _)
  rw [← (BCris.ofPlus_injective p).eq_iff, map_sub, map_mul, map_mul, map_pow, map_natCast,
    ← BCris.phi_ofPlus, ha, hb, map_mul, map_pow, BCris.phi_t, mul_pow, ← mul_assoc, ← mul_assoc,
    ← mul_sub, hu.mul_right_inj]

private theorem eig {n : ℕ} {a : A} {x : BCris p} (ha : f a = u ^ n * x) :
    Φ a = p ^ n * a ↔ φ x = x := by
  simpa only [mul_zero, sub_eq_zero] using
    diff ha (b := 0) (y := 0) (by rw [map_zero, mul_zero])

public theorem phi_sub [ScalarTheory] (y : BCris p) : ∃ x, φ x - x = y := by
  obtain ⟨n, b, hb⟩ := BCris.clear y
  let b' := t p (Cp p) .allPlus * b
  have hb' : f b' = u ^ (n+1) * y := by
    unfold b'
    rw [map_mul, BCris.ofPlus_t, hb, pow_succ', mul_assoc]
  obtain ⟨a, ha⟩ := frob_sub_pow_surjective (n+1) n.succ_pos ((p : A) ^ (n+1) * b')
  obtain ⟨x, hx⟩ : u ^ (n+1) ∣ f a := ((BCris.isUnit_t p).pow _).dvd
  exact ⟨x, (diff hx hb').mp ha⟩

private theorem affineAt (n : ℕ) (x : BdR p) :
    AffineAt (BdRPlus.hull p) x n ↔
      ∃ a : A, Φ a = p ^ n * a ∧ algebraMap _ (BdR p) (f a) = BdR.t p ^ n * x := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [BCris.map_ofPlus, BdR.t, ← BdRPlus.ofCircle_t]
  rfl

public theorem mem_affine (x : BdR p) :
    x ∈ BdR.affine p ↔ Affine (BdRPlus.hull p) x := by
  rw [BdR.mem_affine]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, a, ha⟩ := BCris.clear y
    exact ⟨n, (affineAt ..).mpr ⟨a, (eig ha).mpr hy,
      by rw [ha, map_mul, map_pow, BCris.map_t]⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨a, he, hx⟩ := (affineAt ..).mp h
    obtain ⟨y, ha⟩ : u ^ n ∣ f a := ((BCris.isUnit_t p).pow _).dvd
    rw [ha, map_mul, map_pow, BCris.map_t] at hx
    exact ⟨y, (eig ha).mp he, mul_left_cancel₀ (pow_ne_zero _ (BdR.t_ne_zero p)) hx⟩

variable [ScalarTheory]

public theorem fundamental (x : BdR p) :
    ∃ y : BCris p, φ y = y ∧
      x - algebraMap _ _ y ∈ (algebraMap (BdRPlus p) _).range := by
  obtain ⟨z, hz, hx⟩ := affine_approx (BdRPlus.hull p) x
  obtain ⟨y, hy, rfl⟩ := (mem_affine _).mpr hz
  exact ⟨y, hy, hx⟩

public theorem constants (x : BCris p) (hx : φ x = x)
    (h : algebraMap _ (BdR p) x ∈ (algebraMap (BdRPlus p) _).range) :
    ∃ a : ℚ_[p], algebraMap _ _ a = x := by
  obtain ⟨a, ha⟩ := affine_constants _ ((mem_affine _).mp ⟨x, hx, rfl⟩) h
  exact ⟨a, BCris.injective_of_realization p (by rw [← IsScalarTower.algebraMap_apply]; exact ha)⟩

end

public theorem pairExtension [PeriodRingFacts] [PeriodRealization] [ExtensionTheory] :
    PeriodPairExtension where
  nonempty p _ := ExtensionTheory.extension (BdRPlus.hull p) _ (BdRPlus.ofCircle_t p)
    (BdRPlus.dvr p) (BdR.affine p) mem_affine (BdR.affine_fundamental p)

end OAI.NumberTheory.Langlands.Period.Build
