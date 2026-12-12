module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthLayers
public import Mathlib.Algebra.Ring.Action.ConjAct


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

namespace Layer

open Depth

section
variable {R S : Type} [CommRing R] [CommRing S]

def adj : GL n R →* Module.End R (Matrix n n R) :=
  (DistribMulAction.toModuleEnd R _).comp ConjAct.toConjAct.toMonoidHom

variable (f : R →+* S) (x : GL n R) (Y : Matrix n n R)

theorem adj_apply : adj x Y = x.val * Y * (x⁻¹).val := rfl

theorem adj_sub : adj x Y - Y =
    ((x.val - 1) * Y - Y * (x.val - 1)) * (x⁻¹).val := by
  rw [adj_apply, sub_mul (x.val) 1, mul_sub, one_mul, mul_one,
    sub_sub_sub_cancel_right, sub_mul, mul_assoc Y, Units.mul_inv, mul_one]

theorem adj_map : f.mapMatrix (adj x Y) =
    adj (GeneralLinearGroup.map f x) (f.mapMatrix Y) := by
  rw [adj_apply, map_mul, map_mul]
  rfl

theorem diff_map : f.mapMatrix ((adj x - 1) Y) =
    (adj (GeneralLinearGroup.map f x) - 1) (f.mapMatrix Y) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, adj_map]

theorem pow_map (k : ℕ) : f.mapMatrix (((adj x - 1)^k) Y) =
    ((adj (GeneralLinearGroup.map f x) - 1)^k) (f.mapMatrix Y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, diff_map, ih, pow_succ', Module.End.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem corr_apply (D : Module.End R (Matrix n n R)) :
    corr p D Y = ∑ k ∈ Finset.Ioo 0 p.val, (p.val.choose k / p.val) • ((D ^ (k-1)) Y) := by
  rw [corr, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply]

theorem corr_map : f.mapMatrix (corr p (adj x - 1) Y) =
    corr p (adj (GeneralLinearGroup.map f x) - 1) (f.mapMatrix Y) := by
  simp only [corr_apply, map_sum, map_nsmul, pow_map]

end

variable {K : Type} [Field K]

omit [DecidableEq n] in
theorem corr_surj (D : Module.End K (Matrix n n K)) (hnil : IsNilpotent D)
    (L : Submodule K (Matrix n n K)) (hd : ∀ Y ∈ L, D Y ∈ L) :
    ∀ Y ∈ L, ∃ Z ∈ L, corr p D Z = Y := by
  have stab (Y) (hy : Y ∈ L) : corr p D Y ∈ L := by
    have hp (m : ℕ) : (D^m) Y ∈ L := by
      induction m with
      | zero => simpa
      | succ m ih => rw [pow_succ']; exact hd _ ih
    rw [corr_apply]
    exact L.sum_mem fun _ _ => nsmul_mem (hp _) _
  suffices hini : Function.Injective ⇑(corr p D) by
    let f : Module.End K L := (corr p D).restrict (fun _ => stab _)
    have hin : Function.Injective f := fun _ _ e =>
      Subtype.ext (hini (congrArg Subtype.val e))
    intro Y hY
    obtain ⟨Z,hZ⟩ := (LinearMap.injective_iff_surjective.mp hin) ⟨Y,hY⟩
    exact ⟨Z,Z.prop,congrArg Subtype.val hZ⟩
  rw [injective_iff_map_eq_zero]
  intro Y hY
  obtain ⟨m,hm⟩ := hnil
  have hz : (D^m) Y = 0 := by rw [hm]; rfl
  clear hm
  induction m generalizing Y with
  | zero => simpa using hz
  | succ m ih =>
    have hc : Commute D (corr p D) := Commute.sum_right _ _ _ fun _ _ =>
      ((Commute.refl D).pow_right _).mul_right (Nat.cast_commute _ _).symm
    have h : D Y = 0 := by
      rw [pow_succ] at hz
      apply ih _ _ hz
      rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, hY, map_zero]
    rw [corr_apply, Finset.sum_eq_single_of_mem 1
      (Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, p.prop.one_lt⟩)] at hY
    · simpa [Nat.div_self p.prop.pos] using hY
    · intro k hk hne
      have := (Finset.mem_Ioo.mp hk).1
      rw [show k-1 = k-2+1 by omega, pow_succ, Module.End.mul_apply, h, map_zero, smul_zero]

theorem depth_one (x : GL n ℤ_[p]) :
    x ∈ depth p n 1 ↔ red p x.val = 1 := by
  rw [depth_iff, ← map_one (red p), red_eq_iff, map_one, Depth.small_iff, pow_one]
  rfl

variable (η : F p →+* K)
local notation "b" => η.comp PadicInt.toZMod
local notation "reduceK" => RingHom.mapMatrix b (m := n)

theorem depth_one_map (x : GL n ℤ_[p]) :
    x ∈ depth p n 1 ↔ GeneralLinearGroup.map b x = 1 := by
  rw [depth_one, Units.ext_iff, Units.val_one]
  change _ ↔ η.mapMatrix (red p x.val) = 1
  have h : Function.Injective (η.mapMatrix (m := n)) := Matrix.map_injective η.injective
  rw [← h.eq_iff, map_one]

theorem div_of_zero {Y : Matrix n n ℤ_[p]} (h : reduceK Y = 0) :
    ∃ Z, Y = p.val • Z := by
  have ha (i j : n) : PadicInt.toZMod (Y i j) = 0 := by
    apply η.injective
    rw [map_zero]
    exact congrArg (fun A => A i j) h
  simp_rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at ha
  choose Z hZ using ha
  exact ⟨of Z, Matrix.ext fun i j => (hZ i j).trans (nsmul_eq_mul ..).symm⟩

variable [CharP K p.val]
local notation "d" => (Fintype.card n ^ 2)
local notation "Op" => Module.End K (Matrix n n K)

omit [Fintype n] [DecidableEq n] in
theorem frob (T : Op) (k : ℕ) :
    (T-1) ^ (p.val ^ k) = T ^ (p.val ^ k) - 1 := by
  have h : (p.val : Op) = 0 := by
    rw [← map_natCast (algebraMap K _), CharP.cast_eq_zero, map_zero]
  rw [eq_sub_iff_add_eq]
  simpa only [h, zero_mul, add_zero, sub_add_cancel, one_pow] using
    ((Commute.one_right (T-1)).add_pow_prime_pow_eq p.prop k).symm

omit [DecidableEq n] in
theorem nil_diff (T : Op) (h : ∃ k : ℕ, T ^ (p.val ^ k) = 1) :
    (T-1)^d = 0 := by
  obtain ⟨k,h⟩ := h
  have := (T-1).ker_pow_le_ker_pow_finrank (p.val ^ k)
  rw [frob, h, Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two, sub_self] at this
  exact LinearMap.ext fun Y => this (show Y ∈ LinearMap.ker (0 : Op) from rfl)

theorem p_element (hp : d ≤ p.val) (z : GL n K)
    (h : ∃ k : ℕ, z ^ (p.val ^ k) = 1) :
    z ^ p.val = 1 := by
  obtain ⟨k,h⟩ := h
  have hn := nil_diff p (Algebra.lmul K _ z.val) ⟨k, by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]⟩
  have hn' := pow_eq_zero_of_le (show d ≤ p.val ^ 1 by simpa) hn
  rw [frob, pow_one, sub_eq_zero, ← map_pow] at hn'
  apply Units.ext
  apply Algebra.lmul_injective (R := K)
  rw [Units.val_pow_eq_pow_val, hn', Units.val_one, map_one]

variable (hp : 2*(Fintype.card n ^ 2) ≤ p.val) (x : GL n ℤ_[p])
local notation "D" => (adj x - 1)
local notation "z₀" => GeneralLinearGroup.map b x

variable (hz : ∃ k : ℕ, GeneralLinearGroup.map (η.comp PadicInt.toZMod) x ^ (p.val ^ k) = 1)

include hz in
theorem nil_ad : (adj z₀ - 1) ^ d = 0 := by
  obtain ⟨k,h⟩ := hz
  exact nil_diff p _ ⟨k, by rw [← map_pow, h, map_one]⟩

include hp hz

theorem pow_depth : x ^ p.val ∈ depth p n 1 := by
  rw [depth_one_map p η, map_pow]
  exact p_element p (by omega) _ hz

/-- D^p divided by p, reducing to zero. -/
theorem pow_div (Y : Matrix n n ℤ_[p]) :
    ∃ Z, (D ^ p.val) Y = p.val • Z ∧ reduceK Z = 0 := by
  have hn := nil_ad p η x hz
  obtain ⟨Z,hZ⟩ := div_of_zero p η (Y := (D^d) Y) (by
    rw [pow_map, hn]; rfl)
  refine ⟨(D ^ (p.val-d)) Z, ?_, ?_⟩
  · rw [← map_nsmul, ← hZ, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
  · rw [pow_map, pow_eq_zero_of_le (by omega) hn]
    rfl

variable {A : Matrix n n ℤ_[p]} (hA : HasSlope p 1 (x^p.val) A)
include hA

theorem lift_eq (Y : Matrix n n ℤ_[p]) :
    let U := reduceK Y
    let T := adj z₀ - 1
    reduceK A * U - U * reduceK A = T (corr p T U) := by
  obtain ⟨Z,e,rZ⟩ := pow_div p η hp x hz Y
  let B := (A * Y - Y * A) * ((x ^ p.val)⁻¹).val
  have e₁ : adj (x^p.val) Y - Y = p.val • B := by
    rw [adj_sub, (slope_eq_iff p).mp hA, add_sub_cancel_right, pow_one, ← nsmul_eq_mul,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have hpow := Depth.add_pow p D
  rw [sub_add_cancel] at hpow
  rw [map_pow, hpow, add_right_comm _ 1, LinearMap.add_apply, Module.End.one_apply,
    add_sub_cancel_right, mul_assoc, ← nsmul_eq_mul, LinearMap.add_apply, e, LinearMap.smul_apply,
    ← smul_add] at e₁
  have : IsAddTorsionFree (Matrix n n ℤ_[p]) :=
    inferInstanceAs (IsAddTorsionFree (n → n → ℤ_[p]))
  have e₂ : B = Z + D (corr p D Y) := nsmul_right_injective p.prop.ne_zero e₁.symm
  have einv : reduceK ((x ^ p.val)⁻¹).val = 1 := by
    change (GeneralLinearGroup.map b _).val = _
    rw [map_inv, (depth_one_map p η _).mp hA.mem, inv_one, Units.val_one]
  have := congrArg reduceK e₂
  unfold B at this
  rw [map_mul, map_sub, map_mul, map_mul, einv, mul_one, map_add, rZ,
    zero_add, diff_map, corr_map] at this
  exact this

theorem bracket_eq (Y : Matrix n n K) :
    let T := adj z₀ - 1
    reduceK A * Y - Y * reduceK A = T (corr p T Y) := by
  intro T
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add _ _ h g =>
    rw [mul_add, add_mul, add_sub_add_comm, h, g, map_add, map_add]
  | h_std_basis i j c =>
    have e : single i j c = c • reduceK (single i j 1) := by
      change _ = c • (single i j 1).map b
      rw [map_single, map_one, smul_single, smul_eq_mul, mul_one]
    rw [e, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, map_smul]
    exact congrArg (c • ·) (lift_eq p η hp x hz hA _)

omit hA

theorem adj_residue (H : Subgroup (GL n ℤ_[p])) (hx : x ∈ H)
    (L : Submodule K (Matrix n n K))
    (hl : ∀ Y ∈ L, adj z₀ Y ∈ L) (Y : Matrix n n K) (hy : Y ∈ L) :
    ∃ X ∈ layer p H 1, ∃ Z ∈ L, adj z₀ Y - Y =
      η.mapMatrix X * Z - Z * η.mapMatrix X := by
  obtain ⟨A,hA⟩ := (depth_iff_exists p).mp (pow_depth p η hp x hz)
  obtain ⟨Z,hZ,he⟩ := corr_surj p _ ⟨_,nil_ad p η x hz⟩ L
    (fun _ ht => L.sub_mem (hl _ ht) ht) _ hy
  refine ⟨red p A,(mem_layer p le_rfl).mpr ⟨_,H.pow_mem hx _, A,hA,rfl⟩, Z,hZ,?_⟩
  rw [← he]
  exact (bracket_eq p η hp x hz hA Z).symm

end Layer
end OAI.NumberTheory.Transcendence.MumfordTate.J
