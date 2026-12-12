module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Lattice
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Orbit
import Mathlib.NumberTheory.Chebyshev

/-!
# Reconstruction by a single lattice

To reconstruct L(e), impose tests on a candidate annihilator y:
dot product with the orbit zero mod m (for all m through a cutoff).
For sufficiently short y, this will be *equivalent* to annihilation.

Our key criterion `recover`: any list of successful vectors, short enough
and generating all successful vectors up to a (smaller) size,
gives linear equations cutting out exactly L(e).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open Orbit MumfordTate.E Matrix

/-- Linear observation. -/
lemma dot_mem_span {n R : Type*} [Fintype n] [CommRing R]
    {x : n → R} {s : Set (n → R)} (hx : ∀ z ∈ s, z ⬝ᵥ x = 0)
    {z} (hz : z ∈ Submodule.span R s) : z ⬝ᵥ x = 0 := by
  induction hz using Submodule.span_induction with
  | mem _ h => exact hx _ h
  | zero => simp
  | add _ _ _ _ h h' => rw [add_dotProduct, h, h', add_zero]
  | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]

/-- Quadratic bound on moduli would suffice too. -/
private lemma two_pow_lt_lcm (t : ℕ) : 2^t < Nat.lcmUpto (2*t+4) := by
  refine lt_of_mul_lt_mul_left' (lt_of_lt_of_le ?_ (Chebyshev.two_pow_le_mul_lcmUpto (2*t+4)))
  rw [show 2*t+4=t+4+t by omega, pow_add, pow_add]
  gcongr
  have := Nat.lt_two_pow_self (n := t)
  omega

namespace Linear

variable {G n : Type*} [Group G] [DecidableEq n] [Fintype n]
variable (ρ : G →* GL n ZHat) (e : n → ℤ)

/-- Congruence tests. -/
def Pass (N : ℕ) (y : n → ℤ) : Prop :=
  ∀ (m : ℕ) [NeZero m], m ≤ N → ∀ g : G,
    ((ρ g).val.map (ZHat.mod m) *ᵥ (Int.cast ∘ e)) ⬝ᵥ (Int.cast ∘ y) = 0

variable {ρ e} {W : Summand n} {d N : ℕ} {x y : n → ℤ}

lemma pass_of_dual (h : OrbitCert ρ e W d) (hy : y ∈ W.dual.over ℤ) :
    Pass ρ e N y := by
  intro m _ _ g
  rw [dotProduct_comm]
  exact (W.mem_over_dual _).mp (h.upperAt _ (mem_orbitAt ρ e _ g)) _
    (W.dual.map_mem_over (Int.castRingHom (ZMod m)) hy)

private lemma divisible (h : OrbitCert ρ e W d) (hy : Pass ρ e N y) (hx : x ∈ W.over ℤ) :
    Nat.lcmUpto N ∣ ((d : ℤ) * (x ⬝ᵥ y)).natAbs := by
  refine Finset.lcm_dvd ?_
  intro m hm
  obtain ⟨hm0,hN⟩ := Finset.mem_Icc.mp hm
  let : NeZero m := ⟨by omega⟩
  have hv := h.mod_lower m (W.map_mem_over (Int.castRingHom (ZMod m)) hx)
  change m ∣ _
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]

  rw [show ((x ⬝ᵥ y : ℤ) : ZMod m) = (Int.cast ∘ x) ⬝ᵥ (Int.cast ∘ y)
      by simp [dotProduct], ← nsmul_eq_mul, ← smul_dotProduct]
  refine dot_mem_span ?_ hv
  rintro _ ⟨g,rfl⟩
  exact hy m hN g

/-- How short? -/
def Tiny {ι : Type*} (B : ℕ) (y : ι → ℤ) : Prop :=
  ∀ i, (y i).natAbs ≤ B

/-- A sufficient cutoff N. -/
def cutoff (r B C : ℕ) : ℕ :=
  2*(B * (r * (B*C))).size + 4

lemma dual_of_pass {B C : ℕ} (h : OrbitCert ρ e W d) (hd : d ≤ B) (hB : SmallBasis W B)
    (hy : Pass ρ e (cutoff (Fintype.card n) B C) y) (hs : Tiny C y) :
    y ∈ W.dual.over ℤ := by
  rw [W.dual.mem_over_dual, W.dual_dual, W.over_int_eq_span]
  refine fun z hz => dot_mem_span ?_ hz
  rintro _ ⟨i,rfl⟩
  have hs' : (W.incl.col i ⬝ᵥ y).natAbs ≤ Fintype.card n * (B*C) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => B*C) ?_).trans (by simp)
    intro j _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hB.fwd _ _) (hs _)

  have dd := divisible h hy (W.col_mem_int i)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at dd
  by_contra hne
  apply not_lt_of_ge (Nat.le_of_dvd (mul_pos h.d_pos (Int.natAbs_pos.mpr hne)) dd)
  exact (Nat.mul_le_mul hd hs').trans_lt ((Nat.lt_size_self _).trans (two_pow_lt_lcm _))

/-- Reconstruction criterion. -/
theorem recover {B : ℕ} (h : Small ρ e B) (C : ℕ)
    {ι : Type*} (v : ι → n → ℤ)
    (hv : ∀ i, Pass ρ e (cutoff (Fintype.card n) B C) (v i) ∧ Tiny C (v i))
    (hgen : ∀ z, Pass ρ e (cutoff (Fintype.card n) B C) z → Tiny B z →
      z ∈ Submodule.span ℤ (Set.range v)) :
    satOrbit ρ e = LinearMap.ker (Matrix.of v).mulVecLin := by
  obtain ⟨W,d,hW,hd,hB⟩ := h
  rw [satOrbit_eq hW]
  ext t
  rw [W.mem_over_dual, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · exact fun ht i => ht _ (dual_of_pass hW hd hB (hv i).1 (hv i).2)
  · intro ht
    rw [W.dual.over_int_eq_span]
    refine fun z hz => dot_mem_span ?_ hz
    rintro _ ⟨i,rfl⟩
    refine dot_mem_span ?_ (hgen _ (pass_of_dual hW (W.dual.col_mem_int i))
      (fun j => hB.dual.fwd _ _))
    rintro _ ⟨j,rfl⟩
    exact ht j

end Linear

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
