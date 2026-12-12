module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMark
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Cusp
public import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# p-adic assertions
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open MeasureET ArithKit LaurentSeries
open scoped PowerSeries

variable {B : L.Base}

namespace Evaluate

variable {K : Type} [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [CharZero K]
  {x : K} (nz : x ≠ 0) (hx : ‖x‖ < 1)

variable (K) in
def val : AbsoluteValue ℚ ℝ := (NormedField.toAbsoluteValue K).comp (algebraMap ℚ K).injective

omit [CompleteSpace K] in
lemma nonarch : IsNonarchimedean (val K) := by
  intro a b
  change ‖((a+b : ℚ) : K)‖ ≤ _
  rw [Rat.cast_add]
  exact IsUltrametricDist.isNonarchimedean_norm ..

include hx

omit [CompleteSpace K] in
lemma absolute {s : ℚ⸨X⸩} (hs : HasDenom s) :
    Summable (fun i => ‖(s.coeff i : K) * x ^ i‖) := by
  obtain ⟨M,b⟩ := hs.bounded (nonarch (K := K))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left M)
    rw [norm_mul,zpow_natCast,norm_pow]
    exact mul_le_mul_of_nonneg_right (b i) (by positivity)
  · refine summable_of_ne_finset_zero (s := Finset.range ((-s.order).toNat + 1)) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), Rat.cast_zero, zero_mul, norm_zero]

include nz

def sum (x : K) (s : ℚ⸨X⸩) : K := ∑' i, (s.coeff i : K) * x ^ i

omit nz in
lemma sums {s : ℚ⸨X⸩} (hs : HasDenom s) :
    HasSum (fun i => (s.coeff i : K) * x ^ i) (sum x s) :=
  (absolute hx hs).of_norm.hasSum

-- As in LaurentSeries.HasSumAt.mul.
lemma sum_mul {s t} (hs : HasDenom s) (ht : HasDenom t) :
    sum x (s*t) = sum x s * sum x t := by
  apply HasSum.tsum_eq
  have h := (sums hx hs).mul (sums hx ht) (by
    apply Summable.of_norm
    simpa only [norm_mul] using (absolute hx hs).mul_of_nonneg (absolute hx ht)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  let F (i : ℤ) := Finset.antidiagonal s.isPWO_support t.isPWO_support i
  let g : ((i : ℤ) × F i) → ℤ × ℤ := fun p => p.2
  have inj : Function.Injective g := by
    rintro ⟨i, ij, hi⟩ ⟨j, jk, hj⟩ (rfl : ij = jk)
    obtain rfl := (Finset.mem_antidiagonal.mp hi).2.2
    obtain rfl := (Finset.mem_antidiagonal.mp hj).2.2
    rfl
  refine ((inj.hasSum_iff ?_).mpr h).sigma fun i => ?_
  · intro p hp
    by_cases hs : s.coeff p.1 = 0
    · simp [hs]
    by_cases ht : t.coeff p.2 = 0
    · simp [ht]
    exact (hp ⟨⟨_, p, Finset.mem_antidiagonal.mpr ⟨hs, ht, rfl⟩⟩, rfl⟩).elim
  · rw [HahnSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul, ← Finset.sum_attach (F i)]
    refine (hasSum_fintype _).congr_fun fun j => ?_
    dsimp [g]
    rw [mul_mul_mul_comm, ← zpow_add₀ nz, Rat.cast_mul, (Finset.mem_antidiagonal.mp j.2).2.2]


omit nz hx [CharZero K] [CompleteSpace K] [IsUltrametricDist K] in
lemma sum_unit (i : ℤ) :
    sum x (HahnSeries.single i 1) = x ^ i := by
  simp [sum,HahnSeries.coeff_single,apply_ite,ite_mul]

def sol (nz : x ≠ 0) (hx : ‖x‖ < 1)
    {A : Type} [CommRing A] [Algebra ℚ A] (s : A →+* ℚ⸨X⸩)
    (d : ∀ a, HasDenom (s a)) :
    Sol (algebraMap ℚ K) A :=
  let f : A →+* K :=
    { toFun a := sum x (s a)
      map_zero' := by simp [sum]
      map_add' a b := by
        rw [_root_.map_add]
        apply HasSum.tsum_eq
        simpa only [HahnSeries.coeff_add, Rat.cast_add, add_mul] using
          (sums hx (d a)).add (sums hx (d b))
      map_one' := by
        rw [map_one]
        exact (sum_unit 0).trans (zpow_zero _)
      map_mul' a b := by rw [_root_.map_mul, sum_mul nz hx (d a) (d b)] }
  ⟨f, DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ A)) _)⟩

lemma ordinary (B : L.Base) : aeval x B.line.d ≠ 0 := by
  let s := sol nz hx _ B.hasDenom
  have t : s B.line.t = x := by
    change sum x _ = _
    rw [Line.cusp_t,sum_unit,zpow_one]
  refine ((IsLocalization.map_units B.line.R (⟨_,Submonoid.mem_powers _⟩ :
      Submonoid.powers B.line.d)).map s).ne_zero.imp ?_
  rw [Line.sol_poly,t]
  exact id

omit nz in
lemma ps {s : ℚ⟦X⟧} (d : L.PSDenom s) :
    Summable (fun k => ((PowerSeries.coeff k s : ℚ) : K) * x ^ k) := by
  simpa using (summable_int_iff_summable_nat_and_neg.mp (sums hx d.hasDenom).summable).1

end Evaluate

lemma extends_point {A : Cover B.line} {s : CuspPoint B A}
    (d : ∀ a, HasDenom (s a)) : Extends B s := by
  refine ⟨d, fun p _ x hx h => ⟨⟨Evaluate.sol hx h s.toRingHom d, ?_⟩,
    fun a => Evaluate.sums h (d a)⟩⟩
  change Evaluate.sum x (s (algebraMap B.line.R A B.line.t)) = _
  rw [AlgHom.commutes,Line.cusp_t,Evaluate.sum_unit,zpow_one]

lemma ps_integral {s : ℚ⟦X⟧} (h : L.PSDenom s) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ n, ‖((PowerSeries.coeff n s : ℚ) : ℚ_[p.val])‖ ≤ 1 := by
  obtain ⟨d,nd,b⟩ := h.hasDenom.uniform_bound
  filter_upwards [primes_eventually_norm_eq_one.{0}
    (Algebra.IsAlgebraic.isAlgebraic (d : ℚ)) (by exact_mod_cast nd)] with p e n
  specialize b _ (Evaluate.nonarch (K := ℚ_[p.val])) n
  rw [show Evaluate.val ℚ_[p.val] (d : ℚ) = 1 from e _ (algebraMap ℚ ℚ_[p.val])] at b
  simp at b
  exact b

variable [EtaleAnFacts] {n F I : Type}
  [Fintype n] [DecidableEq n] [Fintype F] [DecidableEq F] [Fintype I]

lemma Ribbon.Shape.disk {R : Ribbon B n F I} {Ω} (h : R.Shape Ω)
    {D : Lift B (F ⊕ n)} (et : ∀ i, Marked D.rho (R.read i)) :
    R.Disk D := by
  choose rd r using h.reader
  choose wd w using h.writer
  refine ⟨fun _ _ _ nz hx => Evaluate.ordinary nz hx B,
    ⟨rd,wd,fun i => ⟨r i,w i⟩,
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        ((ps_integral ((r i).denom j)).and (ps_integral ((w i).denom j))).mono
          (fun _ e k => ⟨e.1 k,e.2 k⟩),
      fun _ _ _ hx i j => ⟨Evaluate.ps hx ((r i).denom j),Evaluate.ps hx ((w i).denom j)⟩⟩,
    et⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
