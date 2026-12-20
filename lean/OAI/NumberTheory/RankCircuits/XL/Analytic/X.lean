module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveWeak
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/- This construction uses Mathlib and the MCurve library in `OAI.NumberTheory.Transcendence`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open LaurentSeries UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

abbrev Series := HahnSeries ℚ ℂ

/-- Divide exponents by width. -/
def expn (N : ℕ) : ℤ →+ ℚ where
  toFun i := i / (N : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [add_div]

lemma expn_apply (N : ℕ) (i : ℤ) : expn N i = i / (N : ℚ) := rfl

lemma expn_strictMono (N : ℕ) [NeZero N] : StrictMono (expn N) := by
  intro i j h
  rw [expn_apply, expn_apply]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (Nat.cast_pos.mpr (NeZero.pos N))

def widen (N : ℕ) [NeZero N] : ℂ⸨X⸩ →ₐ[ℂ] Series :=
  HahnSeries.embDomainAlgHom (expn N)
    (expn_strictMono N).injective (fun _ _ => (expn_strictMono N).le_iff_le)

/-- Include generators from all widths dividing N;
for N=0 this allows every width. -/
def palette (N : ℕ) : Set Series :=
  {s | ∃ M : ℕ, ∃ _ : NeZero M, M ∣ N ∧
    ∃ f : ℍ → ℂ, Weak M 0 f ∧ widen M (expansion M f) = s}

/-- Canonical model subfield at parameter N. -/
def chart (N : ℕ) : IntermediateField ℂ Series :=
  IntermediateField.adjoin ℂ (palette N)

lemma chart_mono {N M : ℕ} (h : N ∣ M) : chart N ≤ chart M := by
  apply IntermediateField.adjoin.mono
  rintro s ⟨m, hm, d, h'⟩
  exact ⟨m, hm, d.trans h, h'⟩

lemma chart_cover {s : Series} (hs : s ∈ chart 0) :
    ∃ N : ℕ, 0 < N ∧ s ∈ chart N := by
  unfold chart at hs
  induction hs using IntermediateField.adjoin_induction with
  | mem s h =>
      obtain ⟨m, hm, _, h⟩ := h
      exact ⟨m, NeZero.pos m, IntermediateField.subset_adjoin _ _
        (show s ∈ palette m from ⟨m, hm, dvd_rfl, h⟩)⟩
  | algebraMap x => exact ⟨1, Nat.one_pos, (chart 1).algebraMap_mem x⟩
  | inv x _ ih =>
      obtain ⟨m, hm, hx⟩ := ih
      exact ⟨m, hm, inv_mem hx⟩
  | add x y _ _ ih jh =>
      obtain ⟨m, hm, hx⟩ := ih
      obtain ⟨n, hn, hy⟩ := jh
      refine ⟨m*n, Nat.mul_pos hm hn, add_mem ?_ ?_⟩
      · exact chart_mono (dvd_mul_right ..) hx
      · exact chart_mono (dvd_mul_left ..) hy
  | mul x y _ _ ih jh =>
      obtain ⟨m, hm, hx⟩ := ih
      obtain ⟨n, hn, hy⟩ := jh
      refine ⟨m*n, Nat.mul_pos hm hn, mul_mem ?_ ?_⟩
      · exact chart_mono (dvd_mul_right ..) hx
      · exact chart_mono (dvd_mul_left ..) hy

/-- Seal expensive data; equal to its input by theorem, not definitionally. -/
opaque stopDeltaWithEq {α : Sort*} (x : α) : {y : α // y = x} := ⟨x, rfl⟩

def stopDelta {α : Sort*} (x : α) : α := (stopDeltaWithEq x).1

lemma stopDelta_eq {α : Sort*} (x : α) : stopDelta x = x :=
  (stopDeltaWithEq x).2

/-- Interface used for opacity. -/
structure Charted where
  sort : Type
  [fld : Field sort]
  [alg : Algebra ℂ sort]
  incl : sort →ₐ[ℂ] Series
  range_iff (s : Series) : s ∈ Set.range incl ↔ s ∈ chart 0

opaque chosen : Charted :=
  { sort := ↥(chart 0)
    incl := (chart 0).val
    range_iff := fun s => by
      constructor
      · rintro ⟨x, rfl⟩
        exact x.prop
      · exact fun h => ⟨⟨s, h⟩, rfl⟩ }

end FieldChart

open FieldChart
open scoped LaurentSeries

/-- The modular function field (all full levels, connected, over ℂ). -/
def X := chosen.sort

instance : Field X := chosen.fld
instance : Algebra ℂ X := chosen.alg

abbrev constX : ℂ →+* X := algebraMap ℂ X

instance : CharZero X where
  cast_injective := fun m n h => Nat.cast_injective (R := ℂ) (constX.injective (by
    simpa only [map_natCast] using h))

/-- q-expansion. -/
def qxp : X →ₐ[ℂ] Series := chosen.incl

lemma range_qxp (s : Series) : s ∈ Set.range qxp ↔ s ∈ chart 0 :=
  chosen.range_iff s

lemma qxp_constX (c : ℂ) : qxp (constX c) = HahnSeries.C c :=
  qxp.commutes c

/-- The principal level-N subfield (all of X if N=0). -/
def full : ℕ → Subfield X :=
  stopDelta (fun N => (chart N).toSubfield.comap qxp.toRingHom)

lemma mem_full {N : ℕ} {f : X} : f ∈ full N ↔ qxp f ∈ chart N := by
  rw [full, stopDelta_eq]; rfl

lemma full_mono {N M : ℕ} (h : N ∣ M) : full N ≤ full M :=
  fun _ hf => mem_full.mpr (chart_mono h (mem_full.mp hf))

lemma full_cover (f : X) : ∃ N, 0 < N ∧ f ∈ full N := by
  obtain ⟨N, h, h'⟩ := chart_cover ((range_qxp (qxp f)).mp ⟨f, rfl⟩)
  exact ⟨N, h, mem_full.mpr h'⟩

lemma full_zero : full 0 = ⊤ := by
  apply top_unique
  intro f _
  exact mem_full.mpr ((range_qxp (qxp f)).mp ⟨f, rfl⟩)

lemma constX_mem_full (N : ℕ) (c : ℂ) : constX c ∈ full N := by
  rw [mem_full, qxp_constX]
  exact (chart N).algebraMap_mem c

namespace FieldChart

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient map as ring hom. -/
def mapH (f : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := HahnSeries.map_add f.toAddMonoidHom

lemma coeff_mapH (f : R →+* S) (x : HahnSeries Γ R) (g : Γ) :
    (mapH f x).coeff g = f (x.coeff g) := rfl

end FieldChart

/-- The subfield defined over K (all q-coefficients in K). -/
def based : Subfield ℂ → Subfield X :=
  stopDelta (fun K => (mapH K.subtype).fieldRange.comap qxp.toRingHom)

lemma mem_based {K : Subfield ℂ} {f : X} :
    f ∈ based K ↔ ∀ g, (qxp f).coeff g ∈ K := by
  rw [based, stopDelta_eq]
  change (∃ s : HahnSeries ℚ K, mapH K.subtype s = qxp f) ↔ _
  constructor
  · rintro ⟨s, hs⟩ g
    rw [← hs, coeff_mapH]
    exact (s.coeff g).property
  · intro h
    refine ⟨⟨fun g => ⟨_, h g⟩, ?_⟩, ?_⟩
    · refine (qxp f).isPWO_support'.mono ?_
      exact fun _ hg hg' => hg (Subtype.ext hg')
    · ext; rfl

lemma constX_mem_based {K : Subfield ℂ} {c : ℂ} :
    constX c ∈ based K ↔ c ∈ K := by
  rw [mem_based, qxp_constX, HahnSeries.C_apply]
  constructor
  · intro h
    simpa only [HahnSeries.coeff_single_same] using h 0
  intro h g
  rw [HahnSeries.coeff_single]
  split
  · exact h
  · exact zero_mem _

lemma based_mono {K L : Subfield ℂ} (h : K ≤ L) : based K ≤ based L :=
  fun _ hf => mem_based.mpr (fun g => h (mem_based.mp hf g))

lemma based_top : based ⊤ = ⊤ := by
  apply top_unique
  intro f _
  exact mem_based.mpr (fun _ => trivial)

/-- Principal level and coefficient field simultaneously. -/
def fiber (N : ℕ) (K : Subfield ℂ) : Subfield X := full N ⊓ based K

lemma mem_fiber {N : ℕ} {K : Subfield ℂ} {f : X} :
    f ∈ fiber N K ↔ f ∈ full N ∧ f ∈ based K := Iff.rfl

lemma constX_mem_fiber {N : ℕ} {K : Subfield ℂ} {c : ℂ} :
    constX c ∈ fiber N K ↔ c ∈ K := by
  rw [mem_fiber, and_iff_right (constX_mem_full ..), constX_mem_based]

lemma fiber_mono {N M : ℕ} {K L : Subfield ℂ} (d : N ∣ M) (h : K ≤ L) :
    fiber N K ≤ fiber M L :=
  inf_le_inf (full_mono d) (based_mono h)

/-! ## Geometric horizontality -/

/-- Nontrivial nonarchimedean, trivial on constants. -/
structure XPlace (v : AbsoluteValue X ℝ) : Prop where
  nonarch : IsNonarchimedean v
  trivial (a : ℂ) (ha : a ≠ 0) : v (constX a) = 1
  nontriv : ∃ f : X, 1 < v f

/-- A nonzero function in L whose divisor is geometrically a multiple of n:
at every place we can divide by an nth power **in L** to get absolute value 1. -/
structure Horiz (L : Subfield X) (n : ℕ) (f : X) : Prop where
  mem : f ∈ L
  ne : f ≠ 0
  unit (v) (hv : XPlace v) : ∃ z ∈ L, v (f / z^n) = 1

namespace Horiz

variable {L L' : Subfield X} {n : ℕ} {f g : X}

theorem mono (hf : Horiz L n f) (h : L ≤ L') : Horiz L' n f := by
  refine ⟨h hf.mem, hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  exact ⟨z, h hz, h₁⟩

theorem nth (hf : f ∈ L) (hf' : f ≠ 0) : Horiz L n (f^n) := by
  refine ⟨pow_mem hf _, pow_ne_zero _ hf', fun v _ => ⟨_, hf, ?_⟩⟩
  rw [div_self (pow_ne_zero _ hf'), map_one]

theorem one : Horiz L n 1 := by
  simpa only [one_pow] using nth (n := n) (one_mem L) one_ne_zero

theorem mul (hf : Horiz L n f) (hg : Horiz L n g) : Horiz L n (f*g) := by
  refine ⟨mul_mem hf.mem hg.mem, mul_ne_zero hf.ne hg.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  obtain ⟨w, hw, h₂⟩ := hg.unit v hv
  refine ⟨_, mul_mem hz hw, ?_⟩
  rw [mul_pow, ← div_mul_div_comm, map_mul, h₁, h₂, one_mul]

theorem inv (hf : Horiz L n f) : Horiz L n f⁻¹ := by
  refine ⟨inv_mem hf.mem, inv_ne_zero hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  refine ⟨_, inv_mem hz, ?_⟩
  rw [inv_pow, ← inv_div', map_inv₀, h₁, inv_one]

theorem div (hf : Horiz L n f) (hg : Horiz L n g) : Horiz L n (f/g) :=
  (div_eq_mul_inv f g).symm ▸ hf.mul hg.inv

theorem raise (hf : Horiz L n f) (r : ℕ) : Horiz L (n*r) (f^r) := by
  refine ⟨pow_mem hf.mem _, pow_ne_zero _ hf.ne, fun v hv => ?_⟩
  obtain ⟨z, hz, h₁⟩ := hf.unit v hv
  exact ⟨_, hz, by rw [pow_mul, ← div_pow, map_pow, h₁, one_pow]⟩

end Horiz
end OAI.NumberTheory.RankCircuits.XL.Analytic
