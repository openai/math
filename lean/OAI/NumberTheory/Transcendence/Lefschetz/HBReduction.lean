module

public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-!
# Betti cohomology and reduction of coefficients

* Criterion for an element to lift from mod m to integral cohomology
  by testing on prime powers.
* Exactness at p-adic cohomology for reduction mod pⁿ. Density of
  integral cohomology (approximation modulo pⁿ).
* Extending integral bases along ℤ → ℤ_[p]. Congruent classes have
  congruent p-adic coordinates.
-/

public section
noncomputable section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

/-! ## Lifting criterion -/

lemma coeffB_kernel_annihilate {m a b : ℕ} (d : a ∣ m) (e : a * b = m)
    (y : X.HB s (ZMod m) i) (hy : X.coeffB s i (ZMod.castHom d (ZMod a)) y = 0) :
    (b : ℤ) • y = 0 := by
  let f := DistribSMul.toAddMonoidHom (ZMod m) (b : ℤ)
  have hf : f a = 0 := by
    change (b : ℤ) • (a : ZMod m) = 0
    simp [mul_comm (b : ZMod m), ← Nat.cast_mul, e]
  let g := ZMod.lift a ⟨f.comp (Int.castAddHom (ZMod m)), by simpa using hf⟩
  have h : g.comp (ZMod.castHom d (ZMod a)).toAddMonoidHom = f := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change g (ZMod.castHom d (ZMod a) z) = _
    rw [map_intCast]
    exact ZMod.lift_coe ..
  change (b : ℤ) • y = 0
  erw [← X.postS_smulMap (SFT.anFunctor s) i (b : ℤ) y]
  change X.postS _ i f y = _
  rw [← h, postS_comp_apply, ← coeffB_apply, hy, map_zero]

lemma mem_range_castB_zmod {m : ℕ} (y : X.HB s (ZMod m) i)
    (h : ∀ (p : Nat.Primes) (n : ℕ) (d : p.val ^ n ∣ m),
      X.coeffB s i (ZMod.castHom d (ZMod _)) y ∈
        LinearMap.range (X.castB s i ℤ (ZMod (p.val ^ n)))) :
    y ∈ LinearMap.range (X.castB s i ℤ (ZMod m)) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero =>
    refine ⟨y, ?_⟩
    erw [← coeffB_algebraMap]
    change X.coeffB s i (algebraMap ℤ ℤ) y = y
    erw [Subsingleton.elim (algebraMap ℤ ℤ) (RingHom.id ℤ), coeffB_id]
  | prime_pow p n hp =>
    specialize h ⟨p,hp⟩ n dvd_rfl
    rw [ZMod.castHom_self, coeffB_id] at h
    exact h
  | coprime a b _ _ hc ha hb =>
    let M := LinearMap.range (X.castB s i ℤ (ZMod (a*b)))
    have aux {u v : ℕ} (e : u*v = a*b) (d : u ∣ a*b)
        (hl : X.coeffB s i (ZMod.castHom d (ZMod u)) y ∈
          LinearMap.range (X.castB s i ℤ (ZMod u))) :
        (v : ℤ) • y ∈ M := by
      obtain ⟨x, hx⟩ := hl
      let x' := X.castB s i ℤ (ZMod (a*b)) x
      have eq := X.coeffB_kernel_annihilate s i d e (y - x')
        (by rw [map_sub, ← hx, coeffB_castB_int, sub_self])
      rw [smul_sub, sub_eq_zero] at eq
      rw [eq]; exact M.smul_mem _ ⟨x,rfl⟩
    obtain ⟨x,z,e⟩ := hc.isCoprime
    rw [← one_smul ℤ y, ← e, add_smul, mul_smul, mul_smul]
    refine M.add_mem (M.smul_mem _ (aux (mul_comm ..) (dvd_mul_left ..)
      (hb _ ?_))) (M.smul_mem _ (aux rfl (dvd_mul_right ..) (ha _ ?_)))
    all_goals
      intro p n d
      rw [← coeffB_comp, ZMod.castHom_comp]
      apply h

/-! ## p-adic reduction -/

open Function

variable (p : ℕ) [Fact p.Prime]

lemma exact_coeffB_toZModPow (n : ℕ) :
    Exact (fun x => (p ^ n : ℤ_[p]) • x)
      (X.coeffB s i (PadicInt.toZModPow (p := p) n)) := by
  let f := DistribSMul.toAddMonoidHom ℤ_[p] (p ^ n : ℤ_[p])
  have hi : Injective f :=
    fun _ _ h => mul_left_cancel₀ (show (p ^ n : ℤ_[p]) ≠ 0 by exact NeZero.ne _) h
  have he : Exact f (PadicInt.toZModPow n).toAddMonoidHom := fun x => by
    change PadicInt.toZModPow n x = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  have h := X.shortExact_postCS (SFT.anFunctor s) hi he (ZMod.ringHom_surjective _)
  have e : ∀ x, (X.postCS (SFT.anFunctor s) f).H i x = (p ^ n : ℤ_[p]) • x :=
    X.postS_smulMap _ i _
  rw [← funext e]
  exact h.les.mid i

variable [HBFinite]

lemma coeffB_toZModPow_mem (n : ℕ) (x : X.HB s ℤ_[p] i) :
    X.coeffB s i (PadicInt.toZModPow n) x ∈
      LinearMap.range (X.castB s i ℤ (ZMod (p ^ n))) := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with
  | tmul => rw [coeffB_castB_int]; exact LinearMap.mem_range_self ..
  | smul c x ih =>
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n c)
    rw [LinearMap.map_smulₛₗ, ← hz, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ ih
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-! ## p-adic integral bases -/

namespace IntegralBasis

variable {X s i} {n : Type*} {b : Basis n ℚ (X.HB s ℚ i)}

lemma padic (hb : X.IntegralBasis s i b) :
    OAI.NumberTheory.Transcendence.IntegralBasis (X.castB s i ℤ_[p] ℚ_[p])
      (X.castBasis s i ℚ ℚ_[p] b) :=
  hb.transport (X.castB s i ℤ ℤ_[p]) ((X.castB s i ℚ ℚ_[p]).restrictScalars ℤ)
    (fun x => (X.castB_castB s i ℤ ℤ_[p] ℚ_[p] x).trans (X.castB_castB ..).symm)
    (X.span_castB ..) (X.castBasis_apply s i ℚ ℚ_[p] b)

lemma coords_padic [Finite n] (hb : X.IntegralBasis s i b) (x : X.HB s ℤ i) :
    (hb.padic p).coords (X.castB s i ℤ ℤ_[p] x) = algebraMap ℤ ℤ_[p] ∘ hb.coords x :=
  hb.coords_map (hb.padic p) _ ((X.castB s i ℚ ℚ_[p]).restrictScalars ℤ)
    (fun z => (X.castB_castB s i ℤ ℤ_[p] ℚ_[p] z).trans (X.castB_castB ..).symm)
    (X.castBasis_apply s i ℚ ℚ_[p] b) x

lemma coords_padic_mod_eq (hb : X.IntegralBasis s i b)
    (k : ℕ) {x y : X.HB s ℤ_[p] i}
    (h : X.coeffB s i (PadicInt.toZModPow k) x =
      X.coeffB s i (PadicInt.toZModPow k) y) :
    PadicInt.toZModPow k ∘ (hb.padic p).coords x =
      PadicInt.toZModPow k ∘ (hb.padic p).coords y := by
  rw [← sub_eq_zero, ← map_sub] at h
  obtain ⟨z, hz⟩ := (X.exact_coeffB_toZModPow s i p k _).mp h
  funext j
  rw [comp_apply, comp_apply, ← sub_eq_zero, ← map_sub,
    ← Pi.sub_apply, ← map_sub, ← hz]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right ..

lemma coords_padic_mod_eq_int [Finite n] (hb : X.IntegralBasis s i b)
    (k : ℕ) {x : X.HB s ℤ_[p] i} {y : X.HB s ℤ i}
    (h : X.coeffB s i (PadicInt.toZModPow k) x =
      X.castB s i ℤ (ZMod (p^k)) y) :
    PadicInt.toZModPow k ∘ (hb.padic p).coords x =
      algebraMap ℤ (ZMod (p^k)) ∘ hb.coords y := by
  rw [← coeffB_castB_int _ _ _ (PadicInt.toZModPow k)] at h
  rw [hb.coords_padic_mod_eq p k h, hb.coords_padic p y]
  exact funext fun j => map_intCast (PadicInt.toZModPow k) (hb.coords y j)

end IntegralBasis

end OAI.NumberTheory.Transcendence.Cell
