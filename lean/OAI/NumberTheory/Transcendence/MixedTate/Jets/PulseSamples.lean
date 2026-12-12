module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseVariation
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-! # Taylor arithmetic of algebraic analytic germs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open Exponential.Siegel Filter Topology Theta
open scoped Matrix.Norms.Elementwise


section
open PowerSeries

attribute [local instance 2000] MvPowerSeries.instAlgebra Polynomial.algebraOfAlgebra

abbrev Series := PowerSeries ℂ

def Arithmetic (s : Series) : Prop :=
  ∀ σ : Gal(ℂ/qbar), PowerSeries.map σ.toRingHom s = s

lemma arithmetic_iff {s} : Arithmetic s ↔ ∀ n, coeff n s ∈ qbar := by
  simp [Arithmetic,PowerSeries.ext_iff,coeff_map,← Fields.fixed_iff_mem]
  exact forall_comm

private lemma arithmetic_of_finite {s : Series}
    (hf : (Set.range fun σ : Gal(ℂ/qbar) => PowerSeries.map σ.toRingHom s).Finite) :
    Arithmetic s := by
  refine arithmetic_iff.mpr fun n => ?_
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have h : IsAlgebraic qbar (coeff n s) :=
    Fields.isAlgebraic_of_countable_orbit _ ((hf.countable.image (coeff n)).mono (by
      rintro _ ⟨σ,rfl⟩
      exact ⟨_,⟨σ,rfl⟩,coeff_map ..⟩))
  exact (h.restrictScalars ℚ).isIntegral

variable {ι : Type}

open MvPolynomial in
private lemma arithmetic_relation {s : Series} {p : MvPolynomial (Option ι) qbar}
    {y : ι → Series} (hy : ∀ i, Arithmetic (y i))
    (h : aeval (fun i => i.elim s y) p = 0)
    {w} (hne : aeval (fun i => i.elim w y) p ≠ 0) :
    Arithmetic s := by
  let q : Polynomial Series :=
    aeval (fun i => i.elim Polynomial.X (Polynomial.C ∘ y)) p
  have eval (v : Series) : q.eval v = aeval (fun i => i.elim v y) p := by
    change (((Polynomial.aeval v).restrictScalars qbar).comp (aeval _)) p = _
    rw [MvPolynomial.comp_aeval]
    congr 2
    funext i
    cases i <;> simp
  have hn : q ≠ 0 := fun e => hne (by rw [← eval,e,Polynomial.eval_zero])
  refine arithmetic_of_finite ((Polynomial.finite_setOfPred_isRoot hn).subset ?_)
  rintro _ ⟨σ,rfl⟩
  let a := PowerSeries.mapAlgHom σ.toAlgHom
  change q.eval (a s) = 0
  rw [eval, ← show (fun i => a (i.elim s y)) = (fun i => i.elim (a s) y) from
    funext (Option.rec rfl (fun i => hy i σ)),
    ← MvPolynomial.comp_aeval (fun i : Option ι => i.elim s y) a, AlgHom.comp_apply,h,map_zero]

open MvPolynomial in
private lemma arithmetic_arc {p : MvPolynomial (Option ι) qbar}
    {y : ℂ → ι → ℂ} (ay : ∀ z i, AnalyticAt ℂ (fun t => y t i) z)
    (hy : ∀ i, Arithmetic (taylorSeries 0 (fun t => y t i)))
    {f} (af : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (fun i => i.elim (f z) (y z)) p = 0)
    (w : ℂ) (hne : aeval (fun i => i.elim w (y 1)) p ≠ 0) :
    Arithmetic (taylorSeries 0 f) := by
  let Y i := taylorSeries 0 (fun t => y t i)
  have commute (g) (ag : AnalyticAt ℂ g (0 : ℂ)) :
      aeval (fun i => i.elim (taylorSeries 0 g) Y) p =
        taylorSeries 0 (fun z => aeval (fun i => i.elim (g z) (y z)) p) := by
    rw [taylorSeries_aeval_mvPolynomial (Option.rec ag (ay 0))]
    congr 2
    funext i; cases i <;> rfl
  refine arithmetic_relation (p := p) hy ?_ (w := taylorSeries 0 (fun _ => w)) ?_
  · rw [commute f af,taylorSeries_congr (g := 0) h,taylorSeries_zero]
  · rw [commute _ analyticAt_const]
    have ha : AnalyticOnNhd ℂ (fun z => aeval (fun i => i.elim w (y z)) p) Set.univ :=
      fun z _ => .aeval_mvPolynomial (Option.rec analyticAt_const (ay z)) p
    exact fun e => hne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial ((taylorSeries_eq_zero_iff (ha 0 trivial)).mp e) trivial)

lemma arithmetic_const {z} (h : z ∈ qbar) : Arithmetic (PowerSeries.C z) :=
  fun σ => by
    have : σ z = z := σ.commutes ⟨_,h⟩
    simp [this]

open MvPolynomial in
/-- Taylor series of a germ algebraic over k(y), along any k-line. -/
lemma arithmetic_line [Fintype ι] {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    {p : MvPolynomial (Option ι) qbar} (hp : p ≠ 0)
    (h : ∀ᶠ y in 𝓝 0, aeval (fun i => i.elim (f y) y) p = 0)
    (v : ι → ℂ) (hv : ∀ i, v i ∈ qbar) :
    Arithmetic (taylorSeries 0 (fun t => f (t • v))) := by
  refine arithmetic_iff.mpr fun n => ?_
  obtain ⟨a,ha⟩ : ∃ a : Option ι → qbar, aeval a p ≠ 0 := by
    by_contra! bad
    exact hp (MvPolynomial.funext fun x => by rw [map_zero,← aeval_eq_eval,bad])
  let d i := (a (some i) : ℂ) - v i
  have hd i : d i ∈ qbar := qbar.sub_mem (a _).property (hv i)
  let x (t : ℂ) := t • v
  let y t := x t + t ^ (n+1) • d
  have ax t : AnalyticAt ℂ x t := analyticAt_id.smul analyticAt_const
  have ay t : AnalyticAt ℂ y t :=
    (ax t).add ((analyticAt_id.pow _).smul analyticAt_const)
  have x0 : x 0 = 0 := zero_smul ..
  have y0 : y 0 = 0 := by simp [y,x0]
  have bx : AnalyticAt ℂ (f ∘ x) 0 := (x0.symm ▸ hf).comp (ax 0)
  have by' : AnalyticAt ℂ (f ∘ y) 0 := (y0.symm ▸ hf).comp (ay 0)
  have ty : Tendsto y (𝓝 0) (𝓝 0) := y0 ▸ (ay 0).continuousAt
  have hgood : Arithmetic (taylorSeries 0 (f ∘ y)) := by
    refine arithmetic_arc (fun z => analyticAt_pi_iff.mp (ay z))
      ?_ by' (ty.eventually h) (a none) ?_
    · intro i
      change Arithmetic (taylorSeries 0 (id * (fun _ => v i) + id ^ (n+1) * (fun _ => d i)))
      intro σ
      rw [taylorSeries_add (analyticAt_id.mul analyticAt_const)
          ((analyticAt_id.pow _).mul analyticAt_const),
        taylorSeries_mul analyticAt_id analyticAt_const,
        taylorSeries_mul (analyticAt_id.pow _) analyticAt_const,
        taylorSeries_pow analyticAt_id,taylorSeries_id,taylorSeries_const,taylorSeries_const,
        map_add,map_mul,map_mul,map_pow,arithmetic_const (hv i) σ,arithmetic_const (hd i) σ]
      simp
    · let j := Algebra.ofId (↥qbar) ℂ
      rw [show (fun i => i.elim ↑(a none) (y 1)) = (fun i => j (a i)) from
            funext (Option.rec rfl (fun i => by simp [y,x,d]; rfl)),
          ← MvPolynomial.comp_aeval a j, AlgHom.comp_apply]
      exact (map_ne_zero j).mpr ha
  have ord : ((n+1 : ℕ) : ℕ∞) ≤ analyticOrderAt ((f ∘ y) - (f ∘ x)) 0 := by
    have ad := Analytic.divDiff_analyticAt hf
    rw [← show (y 0,x 0) = (0,0) by rw [y0,x0]] at ad
    have ac := ad.comp (f := fun t => (y t,x t)) ((ay 0).prod (ax 0))
    refine (natCast_le_analyticOrderAt (by'.sub bx)).mpr ⟨_,
      ((ContinuousLinearMap.apply ℂ ℂ d).analyticAt _).comp ac, ?_⟩
    filter_upwards [(ty.prodMk_nhds
      (show Tendsto x _ (𝓝 0) from x0 ▸ (ax 0).continuousAt)).eventually
        (Analytic.divDiff_eventually hf)] with t ht
    change f (y t) - f (x t) = _
    rw [← ht, show y t - x t = _ from add_sub_cancel_left _ _, map_smul, sub_zero]
    rfl
  have eq := (natCast_le_analyticOrderAt_iff_coeff_taylorSeries (by'.sub bx) _).mp ord n (by omega)
  rw [taylorSeries_sub by' bx,map_sub,sub_eq_zero] at eq
  exact eq ▸ arithmetic_iff.mp hgood n

end

variable {ι : Type} [Fintype ι] {g : ℕ}

structure Variation (T : (ι → ℂ) → Mat g) : Prop where
  analytic : AnalyticAt ℂ T 0
  siegel (z) : IsSiegel (T z)
  relation (a b : TChar g) : θ₀ b (T 0) ≠ 0 →
    ∃ p : MvPolynomial (Option ι) qbar, p ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, MvPolynomial.aeval (fun i => i.elim
        (θ₀ a (T z) / θ₀ b (T z)) z) p = 0

variable {T : (ι → ℂ) → Mat g} {P : Power g} {a b : P.K}

theorem Variation.samples (u : Variation T) (h : P.Good (T 0))
    (x : Rational g) (hb : F (T 0) b (castQ x) ≠ 0)
    (v : ι → ℂ) (hv : ∀ i, v i ∈ qbar) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => ratio (T (t • v)) a b (castQ x)) 0 ∈ qbar := by
  let α := a.val + char x
  let β := b.val + char x
  have ne : θ₀ β (T 0) ≠ 0 := by
    have : P.G (T 0) x b ≠ 0 := by
      rw [P.G_eq (u.siegel _)]
      exact mul_ne_zero (P.gauge_ne _ _) (by simpa [F,zone_castQ] using hb)
    exact fun e => this (by rw [Power.G,e]; simp [zero_pow P.pos.ne'])
  let f z := θ₀ α (T z) / θ₀ β (T z)
  let c := charFactor x a / charFactor x b
  have ac χ := ((u.siegel 0).analyticAt_θ₀ χ).fun_comp u.analytic
  have af : AnalyticAt ℂ f 0 := (ac α).div (ac β) ne
  obtain ⟨p,hp,e⟩ := u.relation α β ne
  have ar := arithmetic_line af hp e v hv
  have av : AnalyticAt ℂ (fun t : ℂ => t • v) 0 := analyticAt_id.smul analyticAt_const
  have tv : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by simpa using av.continuousAt.tendsto
  have eq : (fun t : ℂ => ratio (T (t • v)) a b (castQ x)) =ᶠ[𝓝 0]
      (fun t => (c * f (t • v)) ^ P.d) := by
    filter_upwards [tv.eventually ((ac P.den).continuousAt.eventually_ne h.2)] with t ht
    let τ := T (t • v)
    trans P.G τ x a / P.G τ x b
    · simp only [P.G_eq (show IsSiegel τ from u.siegel _),Pi.smul_apply,smul_eq_mul,
        mul_div_mul_left _ _ (P.gauge_ne τ x),ratio,F,zone_castQ]
      rfl
    · rw [Power.G,Power.G, ← div_pow,mul_div_mul_comm,div_div_div_cancel_right₀ ht]
  rw [iteratedDeriv_eq_factorial_mul_coeff_taylorSeries,taylorSeries_congr eq]
  have afv : AnalyticAt ℂ (fun t : ℂ => c * f (t • v)) 0 :=
    analyticAt_const.mul (AnalyticAt.fun_comp (by simpa using af) av)
  rw [taylorSeries_fun_pow afv,taylorSeries_const_mul]
  refine qbar.mul_mem (qbar.natCast_mem _) (arithmetic_iff.mp (fun σ => ?_) n)
  have hc : c ∈ qbar := qbar.div_mem (charFactor_mem ..) (charFactor_mem ..)
  rw [map_pow,map_mul,arithmetic_const hc σ,ar σ]

theorem Variation.gradient [Analytic.SmoothChow] (u : Variation T)
    (h : P.Good (T 0)) (hb : F (T 0) b 0 ≠ 0) {w : Betti g}
    (hs : Nonempty (Stage (T 0) b w))
    (v : ι → ℂ) (hv : ∀ i, v i ∈ qbar) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ =>
      fderiv ℂ (ratio (T (t • v)) a b) 0 w) 0 ∈ qbar := by
  let t r := T ((r : ℂ) • v)
  have e : t 0 = T 0 := by simp [t]
  obtain ⟨s⟩ : Nonempty (Stage (t 0) b w) := e.symm ▸ hs
  have ht : AnalyticAt ℂ t 0 :=
    AnalyticAt.fun_comp (by rw [zero_smul]; exact u.analytic)
      (analyticAt_id.smul analyticAt_const)
  exact s.gradient_arithmetic ht (e.symm ▸ h) (e.symm ▸ hb)
    (fun _ => u.siegel _) n (fun x hx => u.samples h x (e ▸ hx) v hv n)

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
