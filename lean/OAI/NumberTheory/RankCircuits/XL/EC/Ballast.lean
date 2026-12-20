module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import OAI.NumberTheory.RankCircuits.XL.EC.Cable
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Halcyon
open Polynomial IsLocalRing
open Filter Ultrafilter

def grid : Subring ℚ := (algebraMap ℤ ℚ).range

lemma tested (p : ℚ[X]) (hp : p.Monic) (c : ℚ) (hc : ∀ i, c*p.coeff i ∈ grid)
    {y : ℚ} (hy : p.eval y = 0) : c*y ∈ grid := by
  have : C c * p ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => by rw [coeff_C_mul]; exact hc i
  obtain ⟨q,hq⟩ := (mem_lifts _).mp this
  have r : aeval y q = 0 := by
    rw [← eval_map_algebraMap,hq,eval_mul,hy,mul_zero]
  have l := isIntegral_leadingCoeff_smul q y r
  rw [Algebra.smul_def,
    ← leadingCoeff_map_of_injective (IsFractionRing.injective ℤ ℚ),
    hq, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one] at l
  exact IsIntegrallyClosed.isIntegral_iff.mp l

lemma clear {g : ℚ[X][X]} (m : g.Monic) :
    ∃ d c : ℕ, c ≠ 0 ∧ ∀ j n : ℕ, n ≠ 0 → ∀ y : ℚ,
      (sail g ((n:ℚ)⁻¹*j)).eval y = 0 → c*(n:ℚ)^d*y ∈ grid := by
  let d := g.support.sup fun i => (g.coeff i).natDegree
  let den (p : ℚ[X]) := ∏ i ∈ p.support, (p.coeff i).den
  let c := ∏ i ∈ g.support, den (g.coeff i)
  have pos : 0 < c := Finset.prod_pos fun i _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨d,c,pos.ne',fun j n hn y h => tested _ (m.map _) _ ?_ h⟩
  intro i
  rw [coeff_map]

  by_cases hi : g.coeff i = 0
  · simp [hi]
  replace hi := mem_support_iff.mpr hi
  let p := g.coeff i
  change _ * aeval ((n:ℚ)⁻¹*j) p ∈ grid
  rw [aeval_def,eval₂_eq_sum,sum,Finset.mul_sum]
  refine grid.sum_mem fun k hk => ?_
  let b := p.coeff k
  have kd : k ≤ d := calc
    _ ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
    _ ≤ d := Finset.le_sup (f := fun i => (g.coeff i).natDegree) hi
  have bc : b.den ∣ c := calc
    _ ∣ den p := Finset.dvd_prod_of_mem (fun k => (p.coeff k).den) hk
    _ ∣ c := Finset.dvd_prod_of_mem (fun i => den (g.coeff i)) hi
  obtain ⟨a,ha⟩ := bc
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le kd
  change (c:ℚ) * n ^ d * (b * _) ∈ _
  rw [ha,hl]
  refine ⟨a * b.num * n^l * j^k, ?_⟩
  simp
  rw [← Rat.den_mul_eq_num]
  rw [pow_add,mul_pow,inv_pow]
  field_simp

abbrev U : Filter ℕ := hyperfilter ℕ
abbrev H := Germ U ℚ

def push : (ℕ → ℚ) →+* H := Germ.coeRingHom U
def N : H := push Nat.cast

lemma high (m : ℕ) : (m:H) < N := by
  have ev : ∀ᶠ n : ℕ in U, (m:ℚ) < (n:ℚ) := by
    apply hyperfilter_le_cofinite
    rw [Nat.cofinite_eq_atTop]
    simpa using eventually_gt_atTop m
  exact Germ.coe_lt.mpr ev

lemma positive : 0 < N := by simpa using high 0

def shore : ValuationSubring H where
  carrier := {x | ∃ m : ℕ, |x| ≤ m}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  neg_mem' := by
    rintro x ⟨m,h⟩
    exact ⟨m, by rwa [abs_neg]⟩
  mul_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,l⟩
    exact ⟨m*n,by rw [abs_mul,Nat.cast_mul]; exact mul_le_mul h l (by positivity) (by positivity)⟩
  add_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,l⟩
    exact ⟨m+n,by rw [Nat.cast_add]; exact (abs_add_le ..).trans (add_le_add h l)⟩
  mem_or_inv_mem' x := by
    rcases le_total |x| 1 with h|h
    · exact Or.inl ⟨1, by simpa⟩
    · exact Or.inr ⟨1, by simpa using inv_le_one_of_one_le₀ h⟩

lemma fenced (x : shore) : |(x:H)| < N := by
  obtain ⟨m,h⟩ := x.property
  exact h.trans_lt (high m)

local instance : Algebra ℚ shore :=
  ((Rat.castHom H).codRestrict shore fun q => by
    obtain ⟨m,h⟩ := exists_nat_gt |q|
    refine ⟨m, ?_⟩
    change |(q:H)| ≤ _
    exact_mod_cast h.le).toAlgebra

def τ : shore :=
  ⟨N⁻¹, 1, by
    rw [abs_of_pos (inv_pos.mpr positive)]
    simpa using inv_le_one_of_one_le₀ (show 1 ≤ N by simpa using (high 1).le)⟩

def inc := algebraMap shore H
lemma small : residue shore τ = 0 := by
  by_contra ne
  obtain ⟨x,h⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp ne)
  apply (fenced x).ne
  have l := congrArg inc h
  rw [map_mul,map_one] at l
  change N⁻¹ * (x:H) = 1 at l
  rw [inv_mul_eq_iff_eq_mul₀ positive.ne',mul_one] at l
  rw [l,abs_of_pos positive]

def ballast : AddSubgroup H where
  carrier := {x | ∃ f, push f = x ∧ ∀ᶠ n in U, f n ∈ grid}
  zero_mem' := ⟨0,map_zero _,Eventually.of_forall fun _ => grid.zero_mem⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,h⟩
    exact ⟨-f,map_neg .., h.mono fun _ hx => grid.neg_mem hx⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add ..,(hf.and hg).mono fun _ hl => grid.add_mem hl.1 hl.2⟩

lemma discrete {x : H} (hx : x ∈ ballast) (h : |x| < 1) : x = 0 := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨lo,up⟩ := abs_lt.mp h
  have l : ∀ᶠ n in U, -1 < f n := Germ.coe_lt.mp lo
  have u : ∀ᶠ n in U, f n < 1 := Germ.coe_lt.mp up
  change push f = push 0
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hf,l,u] with n fn ln un
  obtain ⟨i,hi⟩ := fn
  simp at hi
  change f n = 0
  rw [←hi] at ln un ⊢
  norm_cast at ln un ⊢
  omega

def slow (d : ℕ) : Submodule ℚ shore where
  carrier := {x | ∃ c : ℕ, c ≠ 0 ∧ c * N^d * inc x ∈ ballast}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    have l := ballast.add_mem (ballast.nsmul_mem hx b) (ballast.nsmul_mem hy a)
    rw [nsmul_eq_mul,nsmul_eq_mul] at l
    rw [Nat.cast_mul,map_add]
    convert l using 1
    ring
  smul_mem' := by
    rintro q x ⟨a,ha,hx⟩
    refine ⟨a*q.den,mul_ne_zero ha q.den_ne_zero,?_⟩
    have l := ballast.zsmul_mem hx q.num
    have hq : (q.den:H) * (q:H) = q.num := by exact_mod_cast q.den_mul_eq_num
    rw [zsmul_eq_mul,←hq] at l
    rw [Nat.cast_mul,Algebra.smul_def,map_mul]
    change _ * ((q:H) * _) ∈ _
    convert l using 1
    ring

variable {g : ℚ[X][X]}

lemma no_slow (h : Forecast g) (d : ℕ) :
    ∀ᶠ j : ℕ in cofinite, ∀ y ∈ slow d, (sail g (τ*j)).eval y ≠ 0 := by
  let dust := (Ideal.span {τ^(d+1)}).restrictScalars ℚ
  have dis : Disjoint (slow d) dust := by
    rw [Submodule.disjoint_def]
    rintro x ⟨c,hc,hx⟩ hd
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hd
    have eq : c * N^d * inc x = inc (c*z) / N := by
      rw [hz,map_mul,map_mul,map_pow,map_natCast]
      change _ * (N⁻¹^(d+1) * _) = _
      have := positive
      rw [pow_succ,inv_pow]
      field_simp
    have lt : |c * N^d * inc x| < 1 := by
      rw [eq,abs_div,abs_of_pos positive,div_lt_one positive]
      exact fenced (c*z)
    have zero := discrete hx lt
    rw [mul_eq_zero, or_iff_right (mul_ne_zero (Nat.cast_ne_zero.mpr hc)
      (pow_ne_zero _ positive.ne'))] at zero
    exact Subtype.ext zero
  obtain ⟨p,hp,compl⟩ := dis.exists_isCompl
  let L := inc.toAddMonoidHom.comp (p.projection dust compl).toAddMonoidHom
  have kill : ∀ y, τ^(d+1) ∣ y → L y = 0 := by
    intro y dy
    have l : p.projection dust compl y = 0 :=
      Submodule.projection_apply_right compl ⟨y,Ideal.mem_span_singleton.mpr dy⟩
    simp [L,l]

  have ne : inc τ ≠ 0 := inv_ne_zero positive.ne'
  refine (cast_off h inc small ne L (d+1) kill).mono (fun j hj y hy => hj y ?_)
  exact congrArg inc (Submodule.projection_apply_left compl ⟨y,hp hy⟩)

lemma pulls (h : Forecast g) (t : shore) (x : H)
    (hx : (sail g (inc t)).eval x = 0) :
    ∃ y : shore, inc y = x ∧ (sail g t).eval y = 0 := by
  have xi : IsIntegral shore x := by
    rw [← sail_map] at hx
    exact ⟨sail g t,h.monic.map _,(eval_map_algebraMap _ _).symm.trans hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp xi
  refine ⟨y,rfl,?_⟩
  exact Subtype.ext ((follow g inc t y).trans hx)

/-- A Hilbert specialization lemma. -/
theorem halcyon (h : Forecast g) :
    ∀ᶠ j : ℕ in cofinite, ∀ᶠ n : ℕ in U, ¬ ∃ y : ℚ, (sail g ((n:ℚ)⁻¹*j)).eval y = 0 := by
  obtain ⟨d,c,hc,hgrid⟩ := clear h.monic
  refine (no_slow h d).mono fun j hj => ?_
  rcases (hyperfilter ℕ).em
    (fun n : ℕ => ∃ y : ℚ, (sail g ((n:ℚ)⁻¹*j)).eval y = 0) with ev | ev
  swap; · exact ev
  obtain ⟨x,hx⟩ := ev.choice
  let r : ℕ → ℚ := fun n => (n:ℚ)⁻¹*j
  have hx' : (sail g (inc (τ*j))).eval (push x) = 0 := by
    rw [map_mul,map_natCast]
    change (sail g (push r)).eval (push x) = push 0
    rw [← follow]
    refine Germ.coe_eq.mpr (hx.mono fun n hn =>
      (follow g (Pi.evalRingHom _ n) r x).trans hn)
  obtain ⟨y,hy,e⟩ := pulls h _ _ hx'
  refine (hj y ⟨c,hc,?_⟩ e).elim
  rw [hy]
  refine ⟨fun n => c*(n:ℚ)^d*x n,rfl, ?_⟩

  have nz : ∀ᶠ n : ℕ in U, n ≠ 0 := hyperfilter_le_cofinite (eventually_cofinite_ne 0)
  exact (nz.and hx).mono fun n hn => hgrid j n hn.1 _ hn.2

theorem two {f : ℚ[X][X]} (hf : Forecast f) (hg : Forecast g) :
    ∃ t : ℚ, (∀ y, (sail f t).eval y ≠ 0) ∧ (∀ y, (sail g t).eval y ≠ 0) := by
  obtain ⟨j,hj,kj⟩ := ((halcyon hf).and (halcyon hg)).exists
  obtain ⟨n,h,k⟩ := (hj.and kj).exists
  exact ⟨_, not_exists.mp h, not_exists.mp k⟩
