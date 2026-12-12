module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseEngine
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Arithmetic theta expansion, analytically -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open Exponential.Siegel Filter Topology Theta
open scoped Matrix.Norms.Elementwise


section Partial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

private lemma right {f : A × E → ℂ} {x : A × E} (hf : AnalyticAt ℂ f x) (v : E) :
    fderiv ℂ (fun y => f (x.1,y)) x.2 v = fderiv ℂ f x (0,v) :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.comp (f := fun y => (x.1,y)) x.2
    ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _))).fderiv v

lemma analytic_right {f : A × E → ℂ} {x : A × E} (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (fun p : A × E => fderiv ℂ (fun y => f (p.1,y)) p.2 v) x :=
  (((ContinuousLinearMap.apply ℂ ℂ ((0 : A),v)).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ h => (right h v).symm)

variable {f : ℂ × E → ℂ} {x : ℂ × E}

private lemma left (hf : AnalyticAt ℂ f x) :
    deriv (fun t => f (t,x.2)) x.1 = fderiv ℂ f x (1,0) :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.comp (f := fun t => (t,x.2)) x.1
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))).fderiv 1

private lemma analytic_left (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p : ℂ × E => deriv (fun t => f (t,p.2)) p.1) x :=
  (((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × E)).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ h => (left h).symm)

private lemma analytic_iterated (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × E => iteratedDeriv n (fun t => f (t,p.2)) p.1) x := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [iteratedDeriv_succ] using analytic_left ih

private lemma second (hf : AnalyticAt ℂ f x) (u v : ℂ × E) {g : ℂ × E → ℂ}
    (e : g =ᶠ[𝓝 x] fun p => fderiv ℂ f p v) :
    fderiv ℂ g x u = fderiv ℂ (fderiv ℂ f) x u v := by
  rw [e.fderiv_eq]
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp _
    hf.fderiv.differentiableAt.hasFDerivAt).fderiv) u

private lemma flip (hf : AnalyticAt ℂ f x) (v : E) :
    fderiv ℂ (fun y => deriv (fun t => f (t,y)) x.1) x.2 v =
    deriv (fun t => fderiv ℂ (fun y => f (t,y)) x.2 v) x.1 := by
  rw [right (analytic_left hf), left (analytic_right hf v)]
  rw [second hf _ (1,0) (hf.eventually_analyticAt.mono fun _ h => left h),
      second hf _ (0,v) (hf.eventually_analyticAt.mono fun _ h => right h v)]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega _ _

lemma commute (hf : AnalyticAt ℂ f x) (v : E) (n : ℕ) :
    iteratedDeriv n (fun t => fderiv ℂ (fun y => f (t,y)) x.2 v) x.1 =
    fderiv ℂ (fun y => iteratedDeriv n (fun t => f (t,y)) x.1) x.2 v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp_rw [iteratedDeriv_succ]
    rw [flip (analytic_iterated hf n)]
    have t : Tendsto (fun t => (t,x.2)) (𝓝 x.1) (𝓝 x) := tendsto_id.prodMk_nhds tendsto_const_nhds
    exact EventuallyEq.deriv_eq ((t.eventually hf.eventually_analyticAt).mono fun _ h => ih h)

lemma polynomialBound_line {ι : Type} [Fintype ι]
    {f : ℂ × (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ)
    {g : (ι → ℂ) → ℂ} (h : ∀ c, g c = iteratedDeriv n (fun t => f (t,t • c)) 0) :
    PolynomialBound n g := by
  obtain ⟨p,r,hp⟩ := hf
  refine ⟨(iteratedFDeriv ℂ n f 0).toMultilinearMap, fun c => ?_⟩
  change _ = iteratedFDeriv ℂ n f 0 (fun _ => (1,c))
  let L := ContinuousLinearMap.toSpanSingleton ℂ ((1 : ℂ),c)
  obtain ⟨_,hs⟩ := HasFPowerSeriesAt.compContinuousLinearMap
    (show HasFPowerSeriesAt f p (L 0) by rw [map_zero]; exact ⟨_,hp⟩)
  have e : (fun t => f (t,t • c)) = f ∘ L := by ext; simp [L]
  rw [h,e,iteratedDeriv_eq_iteratedFDeriv, ← hs.factorial_smul, ← hp.factorial_smul]
  change _ • p n (fun _ => L 1) = _
  rw [show L 1 = (1,c) by simp [L]]

/-- Differentiate a quotient: bounded poles. -/
lemma poles_iterated {f g : ℂ × E → ℂ}
    (hf : ∀ y, AnalyticAt ℂ f (0,y)) (hg : ∀ y, AnalyticAt ℂ g (0,y))
    (H : ℕ → E → ℂ)
    (h : ∀ n y, g (0,y) ≠ 0 →
      H n y = iteratedDeriv n (fun t => f (t,y) / g (t,y)) 0)
    (n : ℕ) :
    Poles (fun y => g (0,y)) (H n) := by
  have hd y := (hg y).fun_comp (analyticAt_const.prod analyticAt_id)
  let R := poleAlgebra _ hd
  let D (u : ℂ × E → ℂ) (i : ℕ) (y : E) := iteratedDeriv i (fun t => u (t,y)) 0
  have mem (u) (hu : ∀ y, AnalyticAt ℂ u (0,y)) (i) : D u i ∈ R :=
    Poles.entire hd fun y => (analytic_iterated (hu y) i).comp
      (analyticAt_const.prod analyticAt_id)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have step : D f n - ∑ i ∈ Finset.range n,
        (n.choose i : E → ℂ) * H i * D g (n-i) ∈ R :=
      R.sub_mem (mem _ hf n) (sum_mem fun i hi =>
        R.mul_mem (R.mul_mem (natCast_mem _ _) (ih i (Finset.mem_range.mp hi))) (mem _ hg _))
    refine Poles.cancel hd step fun y hy => ?_
    have ht : AnalyticAt ℂ (fun t : ℂ => (t,y)) 0 := analyticAt_id.prod analyticAt_const
    have ag := (hg y).fun_comp (f := fun t => (t,y)) ht
    have ar := ((hf y).fun_comp (f := fun t => (t,y)) ht).fun_div ag hy
    have eq : (fun t => f (t,y)) =ᶠ[𝓝 0]
        (fun t => f (t,y) / g (t,y)) * (fun t => g (t,y)) :=
      (ag.continuousAt.eventually_ne hy).mono fun _ hn => (div_mul_cancel₀ _ hn).symm
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Pi.natCast_apply,
      D,h _ y hy]
    rw [eq.iteratedDeriv_eq n,iteratedDeriv_mul ar.contDiffAt ag.contDiffAt,
        Finset.sum_range_succ, add_sub_cancel_left]
    simp [mul_comm]

end Partial

variable {g : ℕ} {P : Power g}

def ratio (τ : Mat g) (a b : P.K) (v) := F τ a v / F τ b v

lemma zone_eq (τ : Mat g) (v) :
    zone τ v = τ.mulVec (v ∘ Sum.inl) + v ∘ Sum.inr := by
  change (W τ).mulVec v = _
  rw [W,Matrix.fromCols_mulVec,Matrix.one_mulVec]

lemma analytic_zone (τ : Mat g) : AnalyticAt ℂ zone τ := by
  let L : Mat g →ₗ[ℂ] Betti g →L[ℂ] Vec g :=
    { toFun := fun t => zone t - zone 0
      map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by
        simp [zone_eq,Matrix.add_mulVec]
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by
        simp [zone_eq,Matrix.smul_mulVec] }
  exact ((L.toContinuousLinearMap.analyticAt τ).fun_add
    (analyticAt_const (v := zone 0))).congr (.of_forall fun _ => sub_add_cancel ..)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {t : E → Mat g} {u : E} {a b : P.K}

private lemma apply_zone {L : E → Betti g →L[ℂ] Vec g} {v}
    (h : AnalyticAt ℂ L u) (hv : AnalyticAt ℂ v u) :
    AnalyticAt ℂ (fun x => L x (v x)) u :=
  ((ContinuousLinearMap.apply ℂ (E := Betti g) (Vec g)).analyticAt_bilinear _).comp (hv.prod h)

lemma analytic_cover (ht : AnalyticAt ℂ t u) (h : P.Good (t u))
    {z} (hz : AnalyticAt ℂ z u) (a : P.K) :
    AnalyticAt ℂ (fun x => P.F (t x) (z x) a) u :=
  analyticAt_pi_iff.mp ((h.analytic_uncurry _).comp (f := fun x => (t x,z x)) (ht.prod hz)) a

lemma analytic_F (ht : AnalyticAt ℂ t u) (h : P.Good (t u)) (a : P.K) (v) :
    AnalyticAt ℂ (fun p : E × Betti g => F (t p.1) a p.2) (u,v) := by
  have hfst := analyticAt_fst (𝕜 := ℂ) (p := (u,v))
  exact analytic_cover (ht.comp hfst) h
    (apply_zone ((analytic_zone _).comp (ht.comp hfst)) analyticAt_snd) _

lemma analytic_ratio (ht : AnalyticAt ℂ t u) (h : P.Good (t u))
    {v} (hb : F (t u) b v ≠ 0) :
    AnalyticAt ℂ (fun p : E × Betti g => ratio (t p.1) a b p.2) (u,v) :=
  (analytic_F ht h a v).fun_div (analytic_F ht h b v) hb

lemma analytic_gradient (ht : AnalyticAt ℂ t u) (h : P.Good (t u))
    (hb : F (t u) b 0 ≠ 0) (w) :
    AnalyticAt ℂ (fun x => fderiv ℂ (ratio (t x) a b) 0 w) u :=
  (analytic_right (analytic_ratio (a := a) ht h hb) w).comp
    (f := fun x => (x,0)) (analyticAt_id.prod analyticAt_const)

end

namespace Stage

variable {a b : P.K} {w : Betti g} {t : ℂ → Mat g}
  (s : Stage (t 0) b w) (ht : AnalyticAt ℂ t 0) (h : P.Good (t 0))

include ht h in
private theorem polynomial (n : ℕ) {v} (hb : F (t 0) b v ≠ 0) :
    PolynomialBound n (fun c => iteratedDeriv n
      (fun r => ratio (t r) a b (v + s.V c)) 0) := by
  let Z := zone ∘ t
  have hz : AnalyticAt ℂ Z 0 := (analytic_zone _).comp ht
  let D := dslope Z 0
  have he : {r | AnalyticAt ℂ Z r} ∈ 𝓝 0 := hz.eventually_analyticAt
  have hd : AnalyticAt ℂ D 0 :=
    ((Complex.differentiableOn_dslope he).mpr
      (fun _ hr => (show AnalyticAt _ _ _ from hr).differentiableAt.differentiableWithinAt)).analyticAt he
  let z (p : ℂ × (s.index → ℂ)) := Z p.1 v + D p.1 (s.V p.2)
  have fst := analyticAt_fst (𝕜 := ℂ) (p := (0 : ℂ × (s.index → ℂ)))
  have az : AnalyticAt ℂ z 0 :=
    (apply_zone (hz.comp (f := Prod.fst) fst) analyticAt_const).add
      (apply_zone (hd.comp (f := Prod.fst) fst)
        ((s.V.toContinuousLinearMap.analyticAt _).comp analyticAt_snd))
  have e (r c) : z (r, r • c) = Z r (v + s.V c) := by
    have e' : r • D r = Z r - Z 0 := by simpa [D] using sub_smul_dslope Z 0 r
    dsimp only [z]
    rw [map_smul, map_smul, ← smul_apply, e',
      sub_apply, show Z 0 (s.V c) = 0 from s.zone_V c,sub_zero,map_add]
  have F' := analytic_cover (ht.comp (f := Prod.fst) fst) h az
  refine polynomialBound_line ((F' a).fun_div (F' b) ?_) n fun c => ?_
  · simpa [z,F,Z] using hb
  · simp only [Function.comp_apply,e]
    rfl

include s ht h

/-- The gradient has arithmetic Taylor series when viewed in directions
compatible with the de Rham structure. -/
theorem gradient_arithmetic [Analytic.SmoothChow] (hb : F (t 0) b 0 ≠ 0)
    (hs : ∀ r, IsSiegel (t r))
    (n : ℕ)
    (samples : ∀ x, F (t 0) b (castQ x) ≠ 0 →
      iteratedDeriv n (fun r => ratio (t r) a b (castQ x)) 0 ∈ qbar) :
    iteratedDeriv n (fun r => fderiv ℂ (ratio (t r) a b) 0 w) 0 ∈ qbar := by
  let B i v := iteratedDeriv i (fun r => ratio (t r) a b v) 0
  let H i v := if F (t 0) b v = 0 then 0 else B i v
  have hH : Compatible w (H n) := by
    refine s.compatible h hb (N := n) ?_ (fun v hv => ite_eq_left hv)
      (poles_iterated (analytic_F ht h a) (analytic_F ht h b) H
        (fun _ _ hv => ite_eq_right hv) n) ?_
    · intro v k
      have e (r) : ratio (t r) a b (v + castZ k) = ratio (t r) a b v := by
        rw [ratio,F_shift (hs r), F_shift (hs r),
          mul_div_mul_left _ _ (P.autom_ne _ _ _)]
        rfl
      simp [H,B,e,F_shift (hs 0),P.autom_ne]
    · intro v
      simp only [H,s.F_V]
      by_cases hv : F (t 0) b v = 0
      · simp only [hv,ite_true]
        exact ⟨0,fun _ => rfl⟩
      simp only [ite_eq_right hv]
      exact s.polynomial ht h n hv
  have hn := (entire_F h b 0).continuousAt.eventually_ne hb
  rw [commute (analytic_ratio (a := a) ht h hb) w n]
  have hB : Compatible w (B n) := hH.congr (hn.mono fun _ hv => ite_eq_right hv)
  refine hB.arithmetic ?_
  filter_upwards [hn] with v hv
  rintro ⟨x,rfl⟩
  exact samples x hv

end Stage
end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
