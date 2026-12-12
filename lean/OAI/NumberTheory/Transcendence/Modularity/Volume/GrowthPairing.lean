module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthMain
public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthSpec
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Shared.SpecCycle
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # Trace and Fourier inversion: tester interpolation

A separate, characteristic-zero consequence of Pat's trace:
the tester algebra has all its linear functionals realized by
linear combinations of packet evaluations. We use this to avoid
introducing unexpected dependence on passing from `O` to `OBar`.

Here we also deduce interpolation and nonvanishing (`Wide`) from the
growth and duality results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Arith Arith.Local

variable {I : Type*} [Fintype I]

open SpecCycle in
/-- Vanishing moments with positive integer weights. -/
theorem vanishing {K : Type*} [Field K] [CharZero K] (w : I → ℕ)
    (hw : ∀ i, 0 < w i) (x : I → K)
    (h : ∀ n : ℕ, ∑ i, (w i : K) * x i ^ (n+1) = 0)
    (i : I) : x i = 0 := by
  classical
  have e : ∑ j, w j • eAtom (x j) = (∑ j, w j) • eAtom (0 : K) := by
    apply moment_ext
    intro n
    simp only [map_sum, map_nsmul, moment_eAtom]
    cases n with
    | zero => simp
    | succ n => simp [h]
  have le : eAtom (x i) ≤ (∑ j, w j) • eAtom (0 : K) := by
    rw [← e]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nsmul_nonneg (eAtom_nonneg _) _) (Finset.mem_univ i))
    exact le_self_nsmul (eAtom_nonneg _) (hw i).ne'
  by_contra hn
  have h' := le (x i)
  rw [coeff_eAtom, ite_eq_left rfl, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_eAtom, ite_eq_right (Ne.symm hn), smul_zero] at h'
  contradiction

open Module

variable {R T K : Type*} [CommRing R] [IsDomain R]
  [CommRing T] [Algebra R T] [Free R T] [Module.Finite R T]


/-- Rational duality from a trace. -/
theorem duality [Field K] [CharZero K]
    (ι : R →+* K) (hi : Function.Injective ι)
    (ev : I → T →+* K) (sep : ∀ t, (∀ i, ev i t = 0) → t = 0)
    (w : I → ℕ) (hw : ∀ i, 0 < w i) (τ : T →ₗ[R] R)
    (ht : ∀ t, ι (τ t) = ∑ i, (w i : K) * ev i t)
    (f : Dual R T) :
    ∃ c : I → K, ∀ t, ι (f t) = ∑ i, c i * ev i t := by
  classical
  let g : T →ₗ[R] Dual R T := (LinearMap.mul R T).compr₂ τ
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).mpr fun t et =>
      sep t (vanishing w hw (fun i => ev i t) (fun n => ?_))
    have hv : τ (t * t^n) = 0 := DFunLike.congr_fun et (t^n)
    rw [← pow_succ'] at hv
    simpa only [hv, map_zero, map_pow] using (ht (t^(n+1))).symm
  have tor : IsTorsion R (Dual R T ⧸ LinearMap.range g) := by
    have e := (LinearMap.range g).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hg,
      ← (Free.chooseBasis R T).toDualEquiv.finrank_eq] at e
    exact finrank_eq_zero_iff_isTorsion.mp (Nat.add_eq_right.mp e)
  obtain ⟨a,ha⟩ := tor (x := Submodule.Quotient.mk f)
  obtain ⟨t,et⟩ : a.val • f ∈ LinearMap.range g :=
    (Submodule.Quotient.mk_eq_zero _).mp ha
  have ne : ι a.val ≠ 0 := (map_ne_zero_iff ι hi).mpr (nonZeroDivisors.ne_zero a.prop)
  refine ⟨fun i => (ι a.val)⁻¹ * ((w i : K) * ev i t), fun x => ?_⟩
  have hv : a.val * f x = τ (t*x) := DFunLike.congr_fun et.symm x
  rw [← inv_mul_cancel_left₀ ne (ι (f x)), ← map_mul, hv, ht, Finset.mul_sum]
  simp only [map_mul, mul_assoc]

variable {p : Nat.Primes} (F : CoeffField p) (r : I → GR GQ (OBar p))

local notation "O" => integers F

/-- Every integral linear functional on the tester is rationally
a combination of coordinates. -/
def Duality : Prop :=
  ∀ f : tester O r →ₗ[O] O, ∃ c : I → Qpbar p, ∀ t,
    algebraMap O (Qpbar p) (f t) = ∑ i, c i * tester.eval O r i t

variable {F r}

theorem duality_of_trace [Module.Finite O (tester O r)] [Free O (tester O r)]
    {J : Type} [Finite J] {u : ℕ} (μ : Pat.DChar p u J → I → ℕ)
    (τ : tester O r →ₗ[O] Lambda p u J O)
    (ht : ∀ χ t, Lambda.eval χ (τ t) =
      ∑ i, (2 : Qpbar p) * μ χ i * tester.eval O r i t)
    (hw : ∀ i, ∃ χ, 0 < μ χ i) :
    Duality F r := by
  have := Lambda.finite_character (Qpbar p) (Delta p u J)
  let := Fintype.ofFinite (Pat.DChar p u J)
  let ev (i : I) := (algebraMap (OBar p) (Qpbar p)).comp (tester.eval O r i).toRingHom
  let l := Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv O).toLinearMap ∘ₗ τ
  refine duality _ (fun x y h => Subtype.ext (Subtype.ext h)) ev ?_
    (fun i => ∑ χ, 2 * μ χ i) ?_ (Fintype.card (Pat.DChar p u J) • l) ?_
  · exact fun t h => Subtype.ext (funext fun i => Subtype.ext (h i))
  · intro i
    obtain ⟨χ,h⟩ := hw i
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨χ,Finset.mem_univ _,by positivity⟩
  · intro t
    rw [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul]
    refine (Lambda.sum_eval (Qpbar p) (τ t)).symm.trans ?_
    simp_rw [ht]
    push_cast
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rfl

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth


namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Arith Arith.Local IsLocalRing Filter Module

variable {p : Nat.Primes} {F : CoeffField p} {I : Type}
variable {r : I → GR GQ (OBar p)}

local notation "O" => integers F

def component (i : I) : tester (OBar p) r →ₗ[OBar p] Qpbar p :=
  ((Algebra.ofId (OBar p) (Qpbar p)).comp (tester.eval _ r i)).toLinearMap

theorem component_apply (i) (t : tester (OBar p) r) :
    component i t = tester.eval _ r i t := rfl

/-- Norm control extends from the integral tester over the coefficient
ring to the tester over the full integral closure. -/
theorem norm_test (v : tester (OBar p) r →ₗ[OBar p] Qpbar p)
    (c : ℝ) (h : ∀ t, ‖v (tester.extend O r (OBar p) t)‖ ≤ c)
    (t : tester (OBar p) r) : ‖v t‖ ≤ c := by
  have ht : t ∈ Submodule.span (OBar p) (Set.range (tester.extend O r (OBar p))) := by
    rw [tester.span_extend]; trivial
  induction ht using Submodule.span_induction with
  | mem x hx => obtain ⟨s,rfl⟩ := hx; exact h s
  | zero => simpa using h 0
  | add _ _ _ _ ha hb =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  | smul a _ _ ht =>
    rw [map_smul, smul_integers_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.prop).trans ht

theorem norm_test_strict (v : tester (OBar p) r →ₗ[OBar p] Qpbar p)
    (h : ∀ t, ‖v t‖ ≤ 1)
    {t} (ht : t ∈ (maximalIdeal (OBar p)).map (algebraMap (OBar p) (tester (OBar p) r))) :
    ‖v t‖ < 1 := by

  have ht' : t ∈ maximalIdeal (OBar p) • (⊤ : Submodule (OBar p) (tester (OBar p) r)) := by
    rw [Ideal.smul_top_eq_map]; exact ht
  refine Submodule.smul_induction_on ht' (fun a ha b _ => ?_) (fun _ _ ha hb => ?_)
  · rw [map_smul, smul_integers_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans_lt (mem_maximalIdeal_iff_norm.mp ha)
  · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ha hb)

variable [Fintype I]

theorem Duality.test (h : Duality F r) (t : tester O r)
    (ht : tester.extend O r (OBar p) t ∈
      (maximalIdeal (OBar p)).map (algebraMap (OBar p) (tester (OBar p) r)))
    (f : tester O r →ₗ[O] O) :
    f t ∈ maximalIdeal O := by
  obtain ⟨c,hc⟩ := h f
  let v : tester (OBar p) r →ₗ[OBar p] Qpbar p := ∑ i, c i • component i
  have hv (s) : ‖v (tester.extend O r (OBar p) s)‖ = ‖f s‖ := by
    simp only [v, LinearMap.sum_apply, LinearMap.smul_apply, component_apply,
      tester.eval_extend, smul_eq_mul, ← hc, algebraMap_integers_apply, norm_algebraMap']
    rfl
  rw [mem_maximalIdeal_iff_norm, ← hv]
  exact norm_test_strict v (norm_test (F := F) v 1 (fun s => (hv s).le.trans (f s).prop)) ht

open MvPowerSeries

variable {R : CNL (integers F)} {b x : ℕ}

def Stable (R : CNL O) (z : R) (x : ℕ) : Prop :=
  ∀ y ∈ maximalIdeal R ^ (x^9997),
    z-y ∈ (maximalIdeal O).map (algebraMap O R) →
    z ∈ (maximalIdeal O).map (algebraMap O R)

theorem eventually_stable (z : R) : ∀ᶠ x in atTop, Stable R z x := by
  let J := (maximalIdeal O).map (algebraMap O R)
  by_cases hz : z ∈ J
  · exact Eventually.of_forall fun _ _ _ _ => hz
  have hc : IsClosed (J : Set R) := by infer_instance
  have ho := hc.isOpen_compl.preimage (continuous_const (y := z) |>.sub continuous_id)
  obtain ⟨k,hk⟩ := (isAdic_iff.mp (CNL.isAdic R)).2 _
    (ho.mem_nhds (by simpa using hz))
  filter_upwards [eventually_ge_atTop k] with x hx y hy he
  exact (hk (Ideal.pow_le_pow_right (hx.trans (Nat.le_self_pow (by decide) x)) hy) he).elim

section

variable [Free (integers F) (tester (integers F) r)]

theorem Deep.nonvanish [Module.Finite O (tester O r)]
    (h : Deep R b x (tester O r)) (hdu : Duality F r)
    (f : R →ₐ[O] MvPowerSeries (Fin b) (tester O r)) (hf : Function.Surjective f)
    (z : R) (hs : Stable R z x) (hz : z ∉ (maximalIdeal O).map (algebraMap O R))
    (t : tester O r) (he : f z = C t) :
    tester.extend O r (OBar p) t ∉
      (maximalIdeal (OBar p)).map (algebraMap (OBar p) (tester (OBar p) r)) := by
  intro ht
  obtain ⟨u,hu⟩ := Module.projective_lifting_property f.toLinearMap
    (CNL.inclPS O (Fin b) (tester O r)).toLinearMap hf
  have e : f (u t) = C t := (DFunLike.congr_fun hu t).trans (CNL.inclPS_apply («O» := O) ..)
  apply hz
  apply hs (z - u t) (h f hf (RingHom.mem_ker.mpr (by rw [map_sub, he, e, sub_self])))
  let v := Free.chooseBasis O (tester O r)
  rw [sub_sub_cancel, ← v.sum_repr t, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hdu.test t ht (v.coord i)))

end

omit [Fintype I] in
theorem exists_eval_int (r₀ : GR GQ O) (i : I)
    (hi : r i = r₀.map (algebraMap O (OBar p))) :
    ∃ e : tester O r →ₐ[O] O, ∀ t, algebraMap O (OBar p) (e t) = tester.eval O r i t := by
  let α := algebraMap O (OBar p)
  have ha : Function.Injective α := FaithfulSMul.algebraMap_injective ..
  let j := tester.eval O r i
  have h (t : tester O r) : j t ∈ α.range := by
    induction t using tester.induction with
    | base a => rw [j.commutes]; exact ⟨a,rfl⟩
    | tr g => exact ⟨r₀.tr g, by rw [tester.eval_tr, hi, GR.tr_map]⟩
    | det g => exact ⟨(r₀.det g).val, by rw [tester.eval_det, hi, GR.det_map]; rfl⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
  choose e he using h
  refine ⟨{ toFun := e
            map_zero' := by apply ha; rw [he, map_zero, map_zero]
            map_one' := by apply ha; rw [he, map_one, map_one]
            map_add' := fun a b => by apply ha; rw [he, map_add, map_add, he, he]
            map_mul' := fun a b => by apply ha; rw [he, map_mul, map_mul, he, he]
            commutes' := fun a => by apply ha; rw [he, j.commutes]; rfl }, he⟩

/-- Adic depth in `O` versus desired valuation precision. -/
def Reaches (F : CoeffField p) (x : ℕ) : Prop :=
  ∀ a ∈ maximalIdeal (integers F) ^ (x^9997),
    ‖a‖ ≤ ((p.val : ℝ)^(x^9996))⁻¹

variable [FiniteDimensional ℚ_[p] F]

theorem eventually_reaches : ∀ᶠ x in atTop, Reaches F x := by
  have hp : 0 < (p.val : ℝ)⁻¹ := by have := p.2.pos; positivity
  obtain ⟨k,hk⟩ := (isAdic_iff.mp (CNL.isAdic O)).2 _ (Metric.ball_mem_nhds _ hp)
  filter_upwards [eventually_ge_atTop k] with x hx
  have h : maximalIdeal O ^ x ≤ Ideal.span {(p.val : O)} := by
    intro a ha
    rw [mem_span_iff_norm_le, norm_p_integers, ← dist_zero_right]
    exact (Metric.mem_ball.mp (hk (Ideal.pow_le_pow_right hx ha))).le
  intro a ha
  rw [← inv_pow, ← norm_p_integers p F, ← norm_pow, ← mem_span_iff_norm_le,
    ← Ideal.span_singleton_pow]
  rw [show (9997 : ℕ) = 9996+1 by decide, pow_succ' x, pow_mul] at ha
  exact Ideal.pow_right_mono h _ ha

omit [Fintype I] in
/-- Evaluating one extra target can be approximated by a linear functional
on the tester, via lifting to the frame source. -/
theorem Deep.approx [Free O (tester O r)]
    (h : Deep R b x (tester O r)) (hk : Reaches F x)
    {S : Type} [CommRing S] [Algebra O S]
    (f : R →ₐ[O] MvPowerSeries (Fin b) S) (hf : Function.Surjective f)
    (g : S →ₐ[O] tester O r) (hg : Function.Surjective g)
    (e : S →ₐ[O] O) :
    ∃ v : tester O r →ₗ[O] O,
      ∀ t, ‖e t - v (g t)‖ ≤ ((p.val : ℝ)^(x^9996))⁻¹ := by
  let f' := (mapAlgHom g).comp f
  have hf' : Function.Surjective f' := by
    intro z
    choose s hs using fun i => hg (coeff i z)
    obtain ⟨a,ha⟩ := hf s
    refine ⟨a, ?_⟩
    rw [AlgHom.comp_apply, ha]
    exact MvPowerSeries.ext hs
  let u := (e.comp (CNL.constantCoeffAlgHom ..)).comp f
  obtain ⟨l,hl⟩ := Module.projective_lifting_property f'.toLinearMap
    (CNL.inclPS O (Fin b) (tester O r)).toLinearMap hf'
  refine ⟨u.toLinearMap ∘ₗ l, fun t => hk _ ?_⟩
  obtain ⟨a,ha⟩ := hf (C t)
  have ea : u a = e t := by rw [AlgHom.comp_apply, ha]; rfl
  change e t - u (l (g t)) ∈ _
  rw [← ea, ← map_sub]
  refine CNL.map_mem_pow u (h f' hf' (RingHom.mem_ker.mpr ?_))
  have el : f' (l (g t)) = C (g t) :=
    (DFunLike.congr_fun hl _).trans (CNL.inclPS_apply («O» := O) ..)
  rw [map_sub, el, AlgHom.comp_apply, ha, mapAlgHom_apply, map_C]
  exact sub_self _

theorem Deep.wide [Module.Finite O (tester O r)]
    (h : Deep R b x (tester O r)) (hdu : Duality F r)
    (hk : Reaches F x) (z : R) (hs : Stable R z x) :
    Wide b z x r := by
  have : Free O (tester O r) := by infer_instance
  refine ⟨?_, fun f hf => h.nonvanish hdu f hf z hs⟩
  intro r₀ s f hf
  let g : tester O s →ₐ[O] tester O r := tester.reindex O s some
  obtain ⟨e,he⟩ := exists_eval_int (r := s) r₀ none rfl
  obtain ⟨v,hv⟩ := h.approx hk f hf g (tester.reindex_surjective O s some) e
  obtain ⟨c,hc⟩ := hdu v
  let l : tester (OBar p) s →ₗ[OBar p] Qpbar p :=
    component none - ∑ i, c i • component (some i)
  have hl (t) : l t = (tester.eval _ s none t : Qpbar p) -
      ∑ i, c i * tester.eval _ s (some i) t := by
    simp only [l, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      component_apply, smul_eq_mul]
  refine ⟨c, fun t => ?_⟩
  rw [← hl, ← le_div_iff₀ (by have := p.2.pos; positivity), one_div]
  refine norm_test (F := F) l _ (fun a => ?_) t
  have el : l (tester.extend O s (OBar p) a) = algebraMap O (Qpbar p) (e a - v (g a)) := by
    rw [hl, tester.eval_extend, ← he, map_sub, hc]
    rfl
  rw [el, algebraMap_integers_apply, norm_algebraMap']
  exact hv a

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
