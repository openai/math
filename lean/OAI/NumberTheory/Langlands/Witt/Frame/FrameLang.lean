module

public import OAI.NumberTheory.Langlands.Witt.FrameResidue
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLocal
import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lifting solutions of the closing equation

The unique lifting part of Paper 4, Proposition `tag:lifting`,
with a congruence refinement.

Proof: The structures are local by `FrameLocal`, so we can lift
the solution arbitrarily disregarding the equation. This normalizes to
the case of identity residual solution. Then solve by an infinite product:
iterated Frobenius of the normalized datum converges to 1 in the mixed
topology (`FrameFil`). At each bracket depth the partial products are
therefore bounded and thus Cauchy; use completeness. Uniqueness is the same
contraction argument on the quotient of two putative solutions.
-/

namespace OAI.NumberTheory.Langlands.Witt.Frame

open ArithmeticGeometry.Langlands
open LatticeModifications

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "L" => Laurent p (unitBall K)
local notation "k" => Laurent p (resField K)
local notation "R" => Frame p K
local notation "U" => fil p K
variable {n : ℕ} {E : Type} [Finite E] (π : E ≃ E)

open Filter

local notation "M" => MatFamily n E R
local notation "ρ" => MatFamily.map (n := n) (E := E) (red p K)
local notation "F" => MatFamily.shiftMap (n := n) π
  (RingEquiv.toRingHom (frob (p := p) («R» := K)))

private def mf (x : M) (s : ℝ) (i : ℤ) : Prop :=
  ∀ e a b, x e a b ∈ U s i

section
omit [Finite E]

private lemma mf_weaken {x : M} {s t : ℝ} {i j : ℤ}
    (h : mf x t j) (hs : s ≤ t) (hi : i ≤ j) : mf x s i :=
  fun _ _ _ => fil_anti hs hi (h ..)

private lemma mf_mul {x y : M} {s : ℝ} {i j : ℤ}
    (hx : mf x s i) (hy : mf y s j) : mf (x*y) s (i+j) := by
  intro e a b
  rw [Pi.mul_apply, Matrix.mul_apply]
  exact AddSubgroup.sum_mem _ (fun _ _ => mul_mem_fil (hx ..) (hy ..))

private lemma mf_frob {x : M} {s : ℝ} {i : ℤ}
    (h : mf x s i) : mf (F x) (p*s) i :=
  fun _ _ _ => frob_mem_fil (h ..)

private lemma mf_one {s : ℝ} : mf (1 : M) s 0 := by
  intro e a b
  rw [Pi.one_apply, Matrix.one_apply]
  split
  · exact one_mem_fil
  · exact AddSubgroup.zero_mem _

end

private lemma mf_exists (x : M) (s : ℝ) : ∃ i, mf x s i := by
  have : ∀ᶠ i in atBot, ∀ e a b, x e a b ∈ U s i := by
    simp only [eventually_all]
    intro e a b
    obtain ⟨j,hj⟩ := exists_fil (x e a b) s
    filter_upwards [eventually_le_atBot j] with i hi
    exact fil_anti le_rfl hi hj
  exact this.exists

open scoped Topology in
private lemma tendsto_frob {x : M} (hx : ρ x = 0) (s : ℝ) (i : ℤ) :
    ∀ᶠ m : ℕ in atTop, mf (F^[m] x) s i := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e a b, x e a b ∈ U t i := by
    simp only [eventually_all]
    intro e a b
    have hr : red p K (x e a b) = 0 := congrArg (· e a b) hx
    obtain ⟨t,ht,h⟩ := fil_small_of_red (i := i) (x := x e a b)
      (by rw [hr]; exact Laurent.zero_fil _)
    filter_upwards [Ioc_mem_nhdsGT ht] with u hu
    exact fil_anti hu.2 le_rfl h
  obtain ⟨t, ht, h⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and this).exists
  have ht' : 0 < t := ht

  have hiter (m : ℕ) : mf (F^[m] x) ((p:ℝ)^m*t) i := by
    induction m with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]; exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact mf_frob π ih
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (eventually_ge_atTop (s/t))] with m hm
  exact mf_weaken (hiter m) ((div_le_iff₀ ht').mp hm) le_rfl

omit [Finite E] in
private lemma frob_ideal {s : ℝ} {x : R} (hx : x ∈ ideal p K s) : frob x ∈ ideal p K s := by
  rcases le_total 0 s with hs | hs
  · have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact ideal_anti (le_mul_of_one_le_left hs hp) (frob_mem_ideal.mpr hx)
  · have ho : WittVector.teichmuller p (1 : unitBall K) ∈ bracket p K s := by
      rw [teichmuller_mem_bracket, Deep, norm_one, ← pRad_zero (p := p)]
      exact (pRad_strictAnti p).antitone hs
    rw [← algebraMap_mem_ideal, map_one, map_one] at ho
    simpa using Ideal.mul_mem_left _ (frob x) ho

private lemma unique_aux {s : ℝ} {x : M} (hx : ρ x = 0)
    (h : MatFamily.map (Ideal.Quotient.mk (ideal p K s)) (F x) =
      MatFamily.map (Ideal.Quotient.mk (ideal p K s)) x) :
    MatFamily.map (Ideal.Quotient.mk (ideal p K s)) x = 0 := by
  let q := MatFamily.map (n := n) (E := E) (Ideal.Quotient.mk (ideal p K s))
  have hit (m : ℕ) : q (F^[m] x) = q x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ h
      ext e a b
      apply Ideal.Quotient.eq.mpr

      change frob ((F^[m] x) (π.symm e) a b) - frob (x _ _ _) ∈ _
      rw [← map_sub]
      apply frob_ideal
      exact Ideal.Quotient.eq.mp (congrArg (· (π.symm e) a b) ih)
  ext e a b
  suffices x e a b ∈ ideal p K s from Ideal.Quotient.eq_zero_iff_mem.mpr this
  apply ideal_of_fil
  intro i
  obtain ⟨m,hm⟩ := (tendsto_frob π hx s i).exists
  have hd : x e a b - (F^[m] x) e a b ∈ ideal p K s :=
    Ideal.Quotient.eq.mp (congrArg (· e a b) (hit m).symm)
  simpa using (U s i).add_mem (ideal_le_fil hd i) (hm e a b)

public theorem lang_unique_mod {s : ℝ} {b c x y : Gauge n E R}
    (hx : x = Gauge.shiftMap π frob.toRingHom x * b)
    (hy : y = Gauge.shiftMap π frob.toRingHom y * c)
    (hr : Gauge.map (red p K) x = Gauge.map (red p K) y)
    (h : Gauge.map (Ideal.Quotient.mk (ideal p K s)) b =
      Gauge.map (Ideal.Quotient.mk (ideal p K s)) c) :
    Gauge.map (Ideal.Quotient.mk (ideal p K s)) x =
      Gauge.map (Ideal.Quotient.mk (ideal p K s)) y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply Gauge.matrix_injective
  rw [Gauge.matrix_map, map_one, ← sub_eq_zero]
  let z := Gauge.matrix (x*y⁻¹) - 1
  have hz : ρ z = 0 := by
    dsimp only [z]
    rw [map_sub, map_one, ← Gauge.matrix_map, map_mul, map_inv, hr, mul_inv_cancel,
      map_one, sub_self]
  let Q := Gauge.map (n := n) (E := E) (Ideal.Quotient.mk (ideal p K s))
  have hq : Q (Gauge.shiftMap π frob.toRingHom (x*y⁻¹)) = Q (x*y⁻¹) := by
    symm
    calc
      _ = Q ((Gauge.shiftMap π frob.toRingHom x * b) *
          (Gauge.shiftMap π frob.toRingHom y * c)⁻¹) := by rw [← hx, ← hy]
      _ = _ := by
        simp only [map_mul, map_inv, mul_inv_rev]
        have h' : Q b = Q c := h
        rw [h', mul_assoc, mul_inv_cancel_left]
  rw [← map_one (MatFamily.map (n := n) (E := E) (Ideal.Quotient.mk (ideal p K s))), ← map_sub]
  apply unique_aux π hz
  dsimp only [z]
  rw [map_sub, map_one, map_sub, map_sub, ← Gauge.matrix_shiftMap,
    ← Gauge.matrix_map, ← Gauge.matrix_map, hq]

public theorem lang_unique {b x y : Gauge n E R}
    (hx : x = Gauge.shiftMap π frob.toRingHom x * b)
    (hy : y = Gauge.shiftMap π frob.toRingHom y * b)
    (hr : Gauge.map (red p K) x = Gauge.map (red p K) y) : x = y := by
  ext e i j
  rw [← sub_eq_zero]
  apply sep
  intro s
  rw [← Ideal.Quotient.eq]
  exact congrArg (fun z => Gauge.matrix z e i j) (lang_unique_mod π (s := s) hx hy hr rfl)

omit [Finite E] in
private lemma mf_add {s : ℝ} {i : ℤ} {x y : M} (hx : mf x s i) (hy : mf y s i) :
    mf (x+y) s i :=
  fun _ _ _ => (U s i).add_mem (hx ..) (hy ..)

private lemma mf_cauchy {d : M} (hd : ρ d = 1) (a : ℕ → M)
    (ha : ∀ m, a (m+1) = F^[m] d * a m)
    (s : ℝ) (i : ℤ) : ∀ᶠ m in atTop, mf (a (m+1) - a m) s i := by
  have hd' : ρ (d-1) = 0 := by rw [map_sub, map_one, hd, sub_self]
  have ht (j : ℤ) : ∀ᶠ m in atTop, mf (F^[m] d - 1) s j := by
    filter_upwards [tendsto_frob π hd' s j] with m hm
    rwa [iterate_map_sub, iterate_map_one] at hm
  obtain ⟨l,hl⟩ := eventually_atTop.mp (ht 0)
  obtain ⟨j,hj⟩ := mf_exists (a l) s
  have hb (m) (hm : l ≤ m) : mf (a m) s j := by
    induction m, hm using Nat.le_induction with
    | base => exact hj
    | succ m hm ih =>
      rw [ha]
      simpa using mf_mul (mf_add (hl m hm) mf_one) ih
  filter_upwards [eventually_ge_atTop l, ht (i-j)] with m hm h
  rw [ha]
  simpa [sub_mul] using mf_mul h (hb m hm)

omit [Finite E] in
private lemma rho_shift (x : M) :
    ρ (F x) = MatFamily.shiftMap π Laurent.frob.toRingHom (ρ x) := by
  ext
  exact red_frob _

private lemma exists_aux {d : M} (hd : ρ d = 1) :
    ∃ x, x = F x * d ∧ ρ x = 1 := by
  let a (m : ℕ) : M := (fun y => F y * d)^[m] 1
  have ha (m : ℕ) : a (m+1) = F (a m) * d := Function.iterate_succ_apply' ..
  have ha' (m : ℕ) : a (m+1) = F^[m] d * a m := by
    induction m with
    | zero =>
      have : a 0 = 1 := rfl
      rw [ha, this, map_one, one_mul, mul_one]
      rfl
    | succ m ih =>
      calc
        _ = F (F^[m] d * a m) * d := by rw [ha, ← ih]
        _ = _ := by rw [map_mul, mul_assoc, ← ha, Function.iterate_succ_apply']
  have hr (m : ℕ) : ρ (a m) = 1 := by
    induction m with
    | zero => exact map_one _
    | succ m ih => rw [ha, map_mul, rho_shift, ih, map_one, hd, mul_one]
  choose y hy using fun (e : E) (i j : Fin n) =>
    complete_fil (fun m => a m e i j) fun s l =>
      (mf_cauchy π hd a ha' s l).mono fun _ h => h e i j
  let x : M := fun e => Matrix.of (y e)
  have hx (s : ℝ) (l : ℤ) : ∀ᶠ m in atTop, mf (x - a m) s l := by
    simp only [mf, eventually_all]
    exact fun e i j => hy e i j s l

  refine ⟨x, ?_, ?_⟩
  · ext e i j
    rw [← sub_eq_zero]
    apply zero_of_fil
    intro s l
    obtain ⟨v,hv⟩ := mf_exists d s
    obtain ⟨m,h₁,h₂⟩ := ((hx (s/p) (l-v)).and
      ((tendsto_add_atTop_nat 1).eventually (hx s l))).exists
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hf := mf_frob π h₁
    rw [mul_div_cancel₀ _ hp] at hf
    have hg := mf_mul hf hv
    rw [sub_add_cancel, map_sub, sub_mul, ← ha] at hg
    simpa using (U s l).sub_mem (h₂ e i j) (hg e i j)
  · rw [← sub_eq_zero]
    ext e i j
    apply Laurent.eq_zero_of_fil
    intro l
    obtain ⟨m,hm⟩ := (hx 1 l).exists
    rw [← hr m, ← map_sub]
    exact red_fil zero_lt_one (hm e i j)

omit [Finite E] in
private lemma gauge_of_red (x : M) (z : Gauge n E k) (h : ρ x = Gauge.matrix z) :
    ∃ y : Gauge n E R, Gauge.matrix y = x := by
  have hu (e) : IsUnit (x e) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff, RingHom.map_det]
    change (ρ x e).det ≠ 0
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (z e).isUnit).ne_zero
  exact ⟨fun e => (hu e).unit, rfl⟩

omit [Finite E] in
private lemma red_surj_aux (z : Gauge n E k) :
    ∃ y : Gauge n E R, Gauge.map (red p K) y = z := by
  choose f hf using fun e i j => red_surjective p K (Gauge.matrix z e i j)
  let x : M := fun e => Matrix.of (f e)
  have hx : ρ x = Gauge.matrix z := by ext; exact hf _ _ _
  obtain ⟨y,hy⟩ := gauge_of_red x z hx
  refine ⟨y, Gauge.matrix_injective ?_⟩
  rw [Gauge.matrix_map, hy, hx]

private lemma normal_aux (d : Gauge n E R) (hd : Gauge.map (red p K) d = 1) :
    ∃ x : Gauge n E R, x = Gauge.shiftMap π frob.toRingHom x * d ∧
      Gauge.map (red p K) x = 1 := by
  have : ρ (Gauge.matrix d) = 1 := by rw [← Gauge.matrix_map, hd, map_one]
  obtain ⟨x,hx,hr⟩ := exists_aux π this
  obtain ⟨y,rfl⟩ := gauge_of_red x 1 (by rw [hr, map_one])
  refine ⟨y, Gauge.matrix_injective hx, Gauge.matrix_injective ?_⟩
  rw [Gauge.matrix_map, hr, map_one]

public theorem lang_exists (b : Gauge n E R) (z : Gauge n E k)
    (hz : z = Gauge.shiftMap π Laurent.frob.toRingHom z * Gauge.map (red p K) b) :
    ∃ x : Gauge n E R, x = Gauge.shiftMap π frob.toRingHom x * b ∧
      Gauge.map (red p K) x = z := by
  obtain ⟨y,hy⟩ := red_surj_aux z
  let d := Gauge.shiftMap π frob.toRingHom y * b * y⁻¹
  have h : Gauge.map (red p K) (Gauge.shiftMap π frob.toRingHom y) =
      Gauge.shiftMap π Laurent.frob.toRingHom z := by
    rw [← hy]
    exact Gauge.matrix_injective (rho_shift π (Gauge.matrix y))
  have hd : Gauge.map (red p K) d = 1 := by
    dsimp only [d]
    rw [map_mul, map_mul, map_inv, h, hy, ← hz, mul_inv_cancel]
  obtain ⟨x,hx,hr⟩ := normal_aux π d hd
  refine ⟨x*y, ?_, by rw [map_mul, hr, hy, one_mul]⟩
  nth_rw 1 [hx]
  dsimp only [d]
  rw [map_mul, mul_assoc, inv_mul_cancel_right, mul_assoc]

end OAI.NumberTheory.Langlands.Witt.Frame
