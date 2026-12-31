module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Season
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Win
public import OAI.NumberTheory.Langlands.Jordan.Quadrature
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Exchange via the gallery and the offset corridor

Numeric conclusion lemma for P4 center pairing exchange.

* Paired value: the ordinary hub `Deal.bill`.
* Also use a **paid** deal (Y ordinary as before, X now paid).
* Passage: deals good and covering, compatibility via the landing,
  and charged at the station. Produces all the gallery relations:
  a polynomial profile via Hub plotting, per cell (offset mask).
* Corridor: estimate data using that paid deal only. Takes in a
  proposed final reading `r` on the translates. In reference
  volume `v`, the application takes `g.a = -sqrt v`, and `r` is the
  record derivative on the translated center **times** `g.a`.
  Need bins of trials on cells with small collar error, and growth.

Then with `TrialAPI`, the ordinary paired value is `κ` times
the offset integral of the reading.

All `API` hypotheses to be discharged separately; also all actual
station and paid geometry supplying these premises is separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Pair MeasureTheory MvPolynomial Euler
open scoped Ac

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {ι : Type} [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S} {z : Hall.{w} S}

section masks

variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- Overlap and goodness for comparing the ordinary pairing with
the paid-vs-Y polynomial profile. Here `x` is the paid hall and
`z` the ordinary X hall. `χ` is the ordinary charge. -/
structure Passage (bank : Bank S) (g : Game x y M ι)
    (d : Deal z y M) (χ : z.cat → ℝ) : Prop where
  good : d.Good bank
  accounts : d.Accounts bank
  right : ∃ b : Booth y, b.Good ∧ Deal.Quoted bank b g.ψ
  paid : g.d.Good bank
  cover : x.Covers
  normal : ∃ (e : Booth z) (h : Landing S) (p : Port x h) (q : Port z h)
      (w : h.cat → ℝ),
    e.Good ∧ Deal.Quoted bank e χ ∧ Overlap g.d.swap d e p q ∧ h.Bounded w ∧
    χ = w ∘ q.obj ∧
    ∀ Z, eval 0 (diff g.symbol (g.χ Z)) = w (p.obj Z)

variable {bank : Bank S} {g : Game x y M ι} {d : Deal z y M} {χ : z.cat → ℝ}

omit [Finite ι] in
theorem Passage.add (h : Passage bank g d χ) :
    Mask.Add (fun a => d.bill bank a χ g.ψ) := by
  obtain ⟨e,_,_,_,_,he,hq,-⟩ := h.normal
  obtain ⟨b,hb,hψ⟩ := h.right
  have eqn : (fun a => d.bill bank a χ g.ψ) = d.pair e b χ g.ψ :=
    funext fun _ => (h.accounts.account _).eq he hb hq hψ
  exact eqn.symm ▸ (h.accounts.law e b he hb).additive hq hψ

omit [Finite ι] in
theorem Passage.gallery [TensorMeasured S] [PlotAPI.{u,v,w}]
    (h : Passage bank g d χ) (a) : Gallery g a (d.bill bank a χ g.ψ) := by
  obtain ⟨b,hb,K,hψ⟩ := h.right
  obtain ⟨e,ℓ,p,q,w,he,⟨_,hc⟩,ho,hbnd,rfl,hw⟩ := h.normal
  obtain ⟨f,hf⟩ := PlotAPI.exists_plot.{u,v,w} a h.paid.swap h.cover hb hψ
  refine ⟨f,w ∘ p.obj,hw,?_,fun {j t} h => ?_⟩
  · rw [(h.accounts.account a).eq he hb ⟨_,hc⟩ ⟨_,hψ⟩]
    exact hf.pair h.good he ho hbnd hc
  · apply hf.atom
    exact (congrArg (fun dpx : Deal y x M => dpx.Offered a t) (Deal.swap_swap g.d)).mpr h

end masks

variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] {μ : Measure H}

/-- Numerical criterion on a fixed width course. Width and index
types in the applications here are small. -/
structure CorridorCourse {W J : Type} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (g : Game x y (Jordan μ) ι) (Ω : Jordan μ) (κ : ℝ) (r : H → ℝ)
    (D : Rink.Course W J) : Prop where
  valid : D.Valid g.m
  factor_eq : D.κ = κ
  bins (ε : ℝ) : 0 < ε → ∃ p : Finpartition Ω, ∀ a ∈ p.parts,
    ∃ (c : Rink.Collar W) (value : ℝ),
      Rink.Bin g D a (fun b => μ.real b) c value ∧ D.error c ≤ ε ∧
      ∀ h ∈ a, |r h - factor g * value| ≤ ε

/-- Corridor trials on offset cells. -/
structure Corridor (g : Game x y (Jordan μ) ι) (Ω : Jordan μ) (κ : ℝ) (r : H → ℝ) :
    Prop where
  scalar : g.a ≠ 0
  degree : ∃ n, ∀ Z, (g.χ Z).totalDegree ≤ n
  normal : NormalSymbol g.i g.axis g.m g.a g.symbol
  growth (a) : a ≤ Ω → Growth g a
  runs : ∃ (W J : Type) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : TopologicalSpace W)
      (_ : ContinuousAdd W) (_ : ContinuousSMul ℝ W) (D : Rink.Course W J),
    CorridorCourse g Ω κ r D

variable {g : Game x y (Jordan μ) ι} {κ : ℝ} {Ω : Jordan μ}
  [IsFiniteMeasureOnCompacts μ]

variable [TensorMeasured S] [PlotAPI.{u,v,w}] [TrialAPI.{u,v}]
  {bank : Bank S} {d : Deal z y (Jordan μ)}

omit [PlotAPI.{u,v,w}] in
/-- Clearing via any additive gallery value. No lit Y needed. -/
theorem Corridor.clears {r : H → ℝ} {wage : Jordan μ → ℝ}
    (h : Corridor g Ω κ r) (paid : g.d.Good bank) (charge : IsCharge g.ψ)
    (add : Mask.Add wage) (gallery : ∀ a, Gallery g a (wage a)) (hi : IntegrableOn r Ω μ) :
    wage Ω = κ * ∫ x in Ω, r x ∂μ := by
  classical
  obtain ⟨W,J,_,_,_,_,_,D,t⟩ := h.runs
  let c := factor g
  have hz : c ≠ 0 := mul_ne_zero h.scalar (by positivity)
  suffices season : Rink.Season g D Ω (fun a => μ.real a)
      wage ((∫ x in Ω, r x ∂μ) / c) by
    refine season.paired_eq.trans ?_
    rw [t.factor_eq, mul_left_comm, mul_div_cancel₀ _ hz]
  refine {
    course := t.valid
    good := ⟨paid.left,paid.left_complete,paid.toProper,paid.lifts,charge,
      h.degree,h.normal⟩
    area_add := Jordan.maskAdd_real μ
    paired_add := add
    area_nonneg := fun _ => measureReal_nonneg
    gallery := fun a _ => gallery a
    growth := h.growth
    samples := ?_
  }
  intro ε he
  obtain ⟨δ,d0,d1,d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ μ.real Ω * δ ≤ ε * |c| := by
    have : 0 < μ.real Ω + 1 := by positivity
    refine ⟨min ε (ε * |c| / (μ.real Ω + 1)),by positivity,min_le_left ..,?_⟩
    rw [mul_comm _ (min _ _)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans
      ((le_div_iff₀ this).mp (min_le_right ..))
  obtain ⟨q,hq⟩ := t.bins δ d0
  choose coll value bin err hv using hq
  let v (a : Jordan μ) := if ha : a ∈ q.parts then value a ha else 0
  refine ⟨q,v,?_,?_⟩
  · have h (a) (ha : a ∈ q.parts) (x : H) (hx : x ∈ a) :
        ‖r x - v a * c‖ ≤ δ := by
      rw [Real.norm_eq_abs, mul_comm, show v a = value a ha from dite_eq_left ha]
      exact hv a ha x hx
    have qb := Jordan.quadrature (v := fun a => v a * c) hi h
    simp only [smul_eq_mul, Real.norm_eq_abs] at qb
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hz, Finset.sum_mul]
    simp only [mul_assoc]
    exact qb.trans ((mul_comm ..).le.trans d2)
  · intro a ha
    rw [show v a = value a ha from dite_eq_left ha]
    exact ⟨_,bin a ha,(err a ha).trans d1⟩

/-- Exchange: conclusion lemma at one station (real charges). -/
theorem Corridor.exchange {r : H → ℝ} {χ : z.cat → ℝ}
    (h : Corridor g Ω κ r) (p : Passage bank g d χ)
    (_hk : 0 ≤ κ) (hi : IntegrableOn r Ω μ) :
    d.bill bank Ω χ g.ψ = κ * ∫ x in Ω, r x ∂μ := by
  obtain ⟨b,-,_,hq⟩ := p.right
  exact h.clears p.paid hq.range.1 p.add p.gallery hi

/-- Exchange: complex Y-charge with real ordinary X-charge. -/
theorem exchangeInk {r : H → ℂ} {χ : z.cat → ℂ} {ψ : y.cat → ℂ}
    (re : ∃ g : Game x y (Jordan μ) ι,
      Corridor g Ω κ (cr r) ∧ Passage bank g d (cr χ) ∧ g.ψ = cr ψ)
    (im : ∃ g : Game x y (Jordan μ) ι,
      Corridor g Ω κ (ci r) ∧ Passage bank g d (cr χ) ∧ g.ψ = ci ψ)
    (real : ci χ = 0) (hk : 0 ≤ κ) (hi : IntegrableOn r Ω μ) :
    d.ink bank Ω χ ψ = κ * (∫ x in Ω, r x ∂μ) := by
  apply Complex.ext
  · rw [Deal.ink, complex_re, real, map_zero, LinearMap.zero_apply, sub_zero]
    obtain ⟨g,h,p,e⟩ := re
    rw [← e, h.exchange p hk hi.re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact congrArg (κ * ·) (integral_re hi)
  · rw [Deal.ink, complex_im, real, map_zero, LinearMap.zero_apply, add_zero]
    obtain ⟨g,h,p,e⟩ := im
    rw [← e, h.exchange p hk hi.im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact congrArg (κ * ·) (integral_im hi)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
