module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
import all OAI.NumberTheory.Transcendence.Geo.An.Henselian
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Finite extensions inside convergent Laurent series

A simple formal root of a polynomial over convergent Laurent series gives
a convergent root by the analytic implicit function theorem. This upgrades
formal Puiseux lifting of a finite field extension to convergent lifting.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Laurent

open LaurentSeries Filter Polynomial
open scoped _root_.Topology LaurentSeries

local notation "F" => convergentField
local notation "L" => ℂ⸨X⸩

open scoped WithZeroTopology in
private lemma eventually_hasOrder_one : ∀ᶠ x : L in 𝓝 0, x.HasOrder 1 := by
  have ev : ∀ᶠ x : L in 𝓝 0, Valued.v x < WithZero.exp (-1 : ℤ) :=
    (Valued.continuous_valuation_of_surjective (valuation_surjective ℂ)).continuousAt.eventually
      (by rw [map_zero]
          exact WithZeroTopology.hasBasis_nhds_zero.mem_of_mem (WithZero.exp_pos (a := -1)).ne')
  exact ev.mono fun x hx => hasOrder_iff.mpr ((valuation_le_iff_coeff_lt_eq_zero ℂ).mp hx.le)

private lemma exists_analyticAt_of_hasOrder_one {x : L} (hx : x.Converges) (o : x.HasOrder 1) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ x.AtZero g := by
  obtain rfl | h := eq_or_ne x 0
  · exact ⟨_, analyticAt_const, rfl, AtZero.zero⟩
  have := (hasOrder_iff_of_ne_zero h).mp o
  obtain ⟨g, ag, e, -⟩ := hx.atZero.normal
  rw [← Int.toNat_of_nonneg (show 0 ≤ x.order by omega)] at e
  simp_rw [zpow_natCast] at e
  exact ⟨_, (analyticAt_id.pow _).mul ag,
    by rw [Pi.mul_apply, Pi.pow_apply, id_eq, zero_pow (by omega), zero_mul], hx.atZero.congr e⟩

/-- Lift the simple root of the residual equation `1 + y = 0`. -/
private lemma exists_convergent_root_of_order_one {ι : Type} [Fintype ι] (c : ι → L) (d : ι → ℕ)
    (h : ∀ i, (c i).Converges) (o : ∀ i, (c i).HasOrder 1) :
    ∃ y : L, y.Converges ∧ 1 + y + (∑ i, c i * y ^ d i) = 0 := by
  choose g ag g0 hg using fun i => exists_analyticAt_of_hasOrder_one (h i) (o i)
  let p (w : ℂ × ℂ) := 1 + w.2 + ∑ i, g i w.1 * w.2 ^ d i
  have an : AnalyticAt ℂ p (0, -1) :=
    (analyticAt_const.add analyticAt_snd).add (Finset.analyticAt_fun_sum _ fun i _ =>
      ((ag i).comp (f := Prod.fst) (x := (0, -1)) analyticAt_fst).mul (analyticAt_snd.pow _))
  obtain ⟨f, af, -, he⟩ := OAI.NumberTheory.Transcendence.Analytic.HolRing.implicit_root an (by simp [p, g0])
    (by simpa [p, g0] using ((hasDerivAt_id' _).const_add (1 : ℂ))) one_ne_zero
  obtain ⟨y, hy⟩ := exists_atZero af.meromorphicAt
  refine ⟨y, hy.converges, AtZero.unique ?_ AtZero.zero⟩
  filter_upwards [hy, eventually_all.mpr hg, self_mem_nhdsWithin,
    he.filter_mono nhdsWithin_le_nhds] with z fy gc nz ez
  change HasSumAt _ z 0
  rw [← ez]
  exact (HasSumAt.one.add fy).add (HasSumAt.sum _ fun i _ => (gc i).mul (fy.pow nz _) nz)

private lemma dense_convergentField : Dense (F : Set L) := by
  refine coe_range_dense.mono ?_
  rintro _ ⟨a, rfl⟩
  have h (p : ℂ[X]) : ((p : RatFunc ℂ) : L) ∈ F := by
    rw [← RatFunc.coe_coe]
    exact (HasSumAt.polynomial p 1).converges one_ne_zero
  induction a using RatFunc.induction_on with
  | _ p q _ => rw [map_div₀]; exact convergentField.div_mem (h p) (h q)

private lemma eval_add_eq_taylor (p : Polynomial F) (a t : F) :
    p.eval (t + a) = p.eval a + (derivative p).eval a * t +
      ∑ i : Fin p.natDegree, (hasseDeriv (i.val + 2) p).eval a * t ^ (i.val + 2) := by
  rw [← taylor_eval, eval_eq_sum_range' (n := p.natDegree+2) (by simp),
      Finset.sum_range_succ', Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp only [taylor_coeff]
  simp
  abel

/-- A simple formal root guarantees a convergent root. Expand around a sufficiently close
approximation `a` and set `b = p(a) / p'(a)`. After factoring out `p(a)`, the equation for
`a + b * y` reduces to `1 + y = 0`. -/
private lemma exists_convergent_root_of_simple_formal_root (p : Polynomial F) (x : L)
    (hx : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0) :
    ∃ a : F, p.eval a = 0 := by
  let v := algebraMap F L
  let l := comap v (𝓝 x)
  have : l.NeBot := by
    rw [show l = comap Subtype.val (𝓝 x) from rfl, comap_neBot_iff_frequently]
    simpa using mem_closure_iff_frequently.mp (dense_convergentField x)
  have tends (q : Polynomial F) : Tendsto (fun a => v (q.eval a)) l (𝓝 (aeval x q)) := by
    simpa only [Function.comp_def, aeval_algebraMap_apply] using!
      q.continuousAt_aeval.tendsto.comp (tendsto_comap : Tendsto (algebraMap F L) l (𝓝 x))
  let d a := (derivative p).eval a
  let b a := p.eval a / d a
  have ht : Tendsto (fun a => v (b a)) l (𝓝 0) := by
    simp only [b, map_div₀]
    simpa only [hx, zero_div] using! (tends p).div (tends _) hd
  let c a (i : Fin p.natDegree) :=
    (hasseDeriv (i.val + 2) p).eval a / d a * b a ^ (i.val + 1)
  have z i : Tendsto (fun a => v (c a i)) l (𝓝 0) := by
    simp only [c, map_mul, map_div₀, map_pow]
    simpa only [pow_succ, mul_zero] using!
      ((tends (hasseDeriv (i.val + 2) p)).div (tends _) hd).mul (ht.pow (i.val + 1))
  obtain ⟨a, h, k⟩ := ((eventually_all.mpr fun i => (z i).eventually eventually_hasOrder_one).and
    ((tends _).eventually_ne hd)).exists
  have nz : d a ≠ 0 := (map_ne_zero_iff v v.injective).mp k
  obtain ⟨y, hy, he⟩ := exists_convergent_root_of_order_one _ (fun i => i.val + 2) (fun i => (c a i).property) h
  let w : F := ⟨y, hy⟩
  have e : 1 + w + ∑ i, c a i * w ^ (i.val + 2) = 0 := by
    apply v.injective
    simpa only [map_add, map_mul, map_one, map_sum, map_pow, map_zero] using! he
  refine ⟨b a * w + a, ?_⟩
  rw [eval_add_eq_taylor]
  have right := congrArg (p.eval a * ·) e
  rw [mul_zero, mul_add, mul_add, mul_one, Finset.mul_sum] at right
  rw [← right]
  have scale : p.eval a = d a * b a := (mul_div_cancel₀ _ nz).symm
  refine congrArg₂ _ (congrArg₂ _ rfl (?_)) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [scale, mul_assoc]
  · dsimp only [c]
    rw [scale, mul_pow, pow_succ (b a) (i.val + 1)]
    field_simp

theorem atZero_expand {s : L} {f : ℂ → ℂ} (h : s.AtZero f) (e : ℕ+) :
    AtZero (LaurentSeries.expand e s) (fun z => f (z ^ e.val)) := by
  have t : Tendsto (fun z : ℂ => z ^ e.val) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa only [zero_pow e.pos.ne'] using (continuous_pow e.val).tendsto (0 : ℂ)
    · exact mem_of_superset self_mem_nhdsWithin (fun _ hz => pow_ne_zero _ hz)
  exact (t.eventually h).mono fun _ hz => (hasSumAt_expand e).mpr hz

/-- After a power substitution, an embedding into the convergent Laurent series
extends to a finite extension with values in the convergent Laurent series. -/
theorem exists_convergent_extension_after_expand (k E : Type) [Field k] [Field E] [Algebra k E] [CharZero k]
    [FiniteDimensional k E] (f : k →+* L) (h : ∀ a, (f a).Converges) :
    ∃ (e : ℕ+) (g : E →+* L), (∀ x, (g x).Converges) ∧
      ∀ a, g (algebraMap k E a) = LaurentSeries.expand e (f a) := by
  let b := Field.powerBasisOfFiniteOfSeparable k E
  let p := minpoly k b.gen
  have alg : IsIntegral k b.gen := Algebra.IsIntegral.isIntegral _
  obtain ⟨e, sp⟩ := Puiseux.splits (p.map f)
  let j := (LaurentSeries.expand e).toRingHom.comp f
  let i := j.codRestrict F (fun a => (atZero_expand (h a).atZero e).converges)
  have spl : ((p.map i).map (algebraMap F L)).Splits := by
    rw [Polynomial.map_map]
    rw [Polynomial.map_map] at sp
    exact sp
  obtain ⟨x, hx⟩ := spl.exists_eval_eq_zero (by
    rw [degree_map, degree_map]; exact (minpoly.degree_pos alg).ne')
  rw [eval_map_algebraMap] at hx
  have sep : (p.map i).Separable := (minpoly.irreducible alg).separable.map
  obtain ⟨a, ha⟩ := exists_convergent_root_of_simple_formal_root _ _ hx (sep.aeval_derivative_ne_zero hx)
  let := i.toAlgebra
  let g := b.lift a (show aeval a p = 0 by rwa [← eval_map_algebraMap])
  refine ⟨e, (algebraMap F L).comp g.toRingHom, fun x => (g x).property,
    fun a => congrArg Subtype.val (g.commutes a)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Laurent
