module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.FiberInput
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

noncomputable section


namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Rigidity

open Denominators PowerSeries Module Filter Topology

variable {O O' : Orbit}

section

variable [GaloisTheory]

public theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular.Orbit.span_equivariant (O : Orbit) :
    Submodule.span ℂ {x | O.Equivariant x} = ⊤ := by
  let V := Submodule.span ℂ {x | O.Equivariant x}
  have mul {a y} (ha : O.Equivariant a) (hy : y ∈ V) : a * y ∈ V := by
    induction hy using Submodule.span_induction with
    | mem b hb =>
      exact Submodule.subset_span (show O.Equivariant _ from fun σ f => by
        rw [Pi.mul_apply, map_mul, ha, show σ (b f) = _ from hb σ f]; rfl)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih ih' => rw [mul_add]; exact add_mem ih ih'
    | smul _ _ _ ih => rw [mul_smul_comm]; exact V.smul_mem _ ih
  have peak (f : O) (s : Finset O) (hf : f ∉ s) :
      ∃ x ∈ V, x f ≠ 0 ∧ ∀ g ∈ s, x g = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, Submodule.subset_span (show O.Equivariant 1 from fun σ _ => map_one σ),
        one_ne_zero, by simp⟩
    | @insert g s _ ih =>
      simp only [Finset.mem_insert, not_or] at hf
      obtain ⟨x,hx,ne,h⟩ := ih hf.2
      obtain ⟨n,hn⟩ : ∃ n, f.val.a n ≠ g.val.a n := by
        by_contra! h
        exact hf.1 (Orbit.val_injective (GaloisTheory.a_injective (funext h)))
      let a (i : O) := i.val.a n
      have ha : O.Equivariant a := by intro σ i; simp only [a, Orbit.gal_val, GaloisTheory.gal_a]
      refine ⟨_, V.sub_mem (mul ha hx) (V.smul_mem (a g) hx), ?_, ?_⟩
      · exact sub_ne_zero.mpr (fun h => hn (mul_right_cancel₀ ne h))
      · simp +contextual [h]
  refine top_unique (fun y _ => ?_)
  choose x hx ne h using fun f => peak f (Finset.univ.erase f) (Finset.notMem_erase _ _)
  have e : y = ∑ f, (y f / x f f) • x f := by
    funext g
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · exact (div_mul_cancel₀ _ (ne g)).symm
    · intro f _ hfg; rw [Pi.smul_apply, h f g (by simp [Ne.symm hfg]), smul_zero]
  rw [e]
  exact sum_mem fun f _ => V.smul_mem _ (hx f)

theorem basis (O : Orbit) : ∃ b : Basis O ℂ (Vec O), ∀ i, O.Equivariant (b i) := by
  obtain ⟨s,hs,hspan,hli⟩ := exists_linearIndependent ℂ {x | O.Equivariant x}
  let b := Basis.mk hli (by rw [Subtype.range_val, hspan, O.span_equivariant])
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ℂ _)), fun i => ?_⟩
  rw [Basis.reindex_apply]
  simp only [b, Basis.coe_mk]
  exact hs (Subtype.property _)

end

/-! ### The local analytic solution -/

def pfun (f : O) : ℂ → ℂ := diskPrim 1 f.val

theorem an_pfun (f : O) : AnalyticAt ℂ (pfun f) 0 :=
  f.val.width.analytic 0 (Metric.mem_ball_self one_pos)

theorem an_prim : AnalyticAt ℂ (prim O) 0 := .pi an_pfun

theorem prim0 : prim O 0 = 0 := funext fun _ => diskPrim_zero ..

local notation "cf" => PowerSeries.coeff

theorem pseries (f : O) : taylorSeries 0 (pfun f) = f.val.logSeries := by
  ext n
  rw [pfun, f.val.width.taylor, diskCoeff, Newform.logSeries, coeff_mk,
    Nat.cast_one, Nat.cast_one, one_mul]
  rfl

theorem linear (f : O) : cf 1 f.val.logSeries = 1 := by
  simp [Newform.logSeries, f.val.a_one]

theorem dir_prim (x : ℂ) (f : O) : fderiv ℂ (prim O) 0 x f = x := by
  have d : deriv (fun x => prim O x f) 0 = 1 := by
    change deriv (pfun f) 0 = 1
    rw [← coeff_one_taylorSeries, pseries, linear]
  rw [deriv, fderiv_apply an_prim.differentiableAt] at d
  change fderiv ℂ (prim O) 0 1 f = 1 at d
  nth_rw 1 [← mul_one x]
  rw [← smul_eq_mul, map_smul, Pi.smul_apply, d, smul_eq_mul, mul_one]

variable (b : Basis O ℂ (Vec O))

def diag (i : O) : Vec O →ₗ[ℂ] Vec O := LinearMap.mulLeft ℂ (b i)

theorem inverse : ∃ p : Vec O → Vec O, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
    ∀ᶠ x in 𝓝 0, lhs (diag b) (p x) = x := by
  let F := lhs (diag b)
  let D (i) := (diag b i).toContinuousLinearMap
  let P (i : O) : Vec O →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have an (i) : AnalyticAt ℂ (D i ∘ prim O ∘ P i) 0 :=
    ((D i).analyticAt _).comp (an_prim.comp_of_eq ((P i).analyticAt 0) rfl)
  have a : AnalyticAt ℂ F 0 := Finset.analyticAt_fun_sum _ (fun i _ => an i)
  let e := b.equivFun.symm.toContinuousLinearEquiv
  have d : fderiv ℂ F 0 = e.toContinuousLinearMap := by
    change fderiv ℂ (fun x => ∑ i, (D i ∘ prim O ∘ P i) x) 0 = _
    rw [fderiv_fun_sum (fun i _ => (an i).differentiableAt)]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [sum_apply]
    change _ = b.equivFun.symm x
    rw [b.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ap : DifferentiableAt ℂ (prim O) (P i 0) := an_prim.differentiableAt
    rw [fderiv_comp _ (D i).differentiableAt (ap.comp _ (P i).differentiableAt),
      fderiv_comp _ ap (P i).differentiableAt, (D i).fderiv, (P i).fderiv, map_zero]
    exact funext fun f => show b i f * fderiv ℂ (prim O) 0 (x i) f = x i * b i f by
      rw [dir_prim, mul_comm]
  have z : F 0 = 0 := by simp [F,lhs,prim0]
  have h := a.hasStrictFDerivAt
  rw [d] at h
  refine ⟨h.localInverse _ _ _, ?_, ?_, ?_⟩
  · nth_rw 2 [← z]
    exact (h.toOpenPartialHomeomorph F).analyticAt_symm' h.mem_toOpenPartialHomeomorph_source a d
  · exact (congrArg _ z.symm).trans h.localInverse_apply_image
  · simpa only [z] using h.eventually_right_inverse

variable (A : Matrix O O' ℂ)

structure Solution (p : Pair O → Vec O) : Prop where
  an : AnalyticAt ℂ p 0
  zero : p 0 = 0
  eqn : ∀ᶠ t in 𝓝 0, lhs (diag b) (p t) = t.1 + A.mulVecLin (prim O' t.2)

theorem solution : ∃ p, Solution b A p := by
  obtain ⟨p,ap,z,h⟩ := inverse b
  let y (t : Pair O) := t.1 + A.mulVecLin (prim O' t.2)
  have ay : AnalyticAt ℂ y 0 := analyticAt_fst.add
    ((A.mulVecLin.toContinuousLinearMap.analyticAt _).comp
      (an_prim.comp_of_eq analyticAt_snd rfl))
  have y0 : y 0 = 0 := by simp [y,prim0]
  have ht : Tendsto y (𝓝 0) (𝓝 0) := y0 ▸ ay.continuousAt.tendsto
  exact ⟨p ∘ y, ap.comp_of_eq ay y0, (congrArg p y0).trans z, ht.eventually h⟩

structure Formal (Q : O → PowerSeries ℂ) : Prop where
  zero (i) : (Q i).constantCoeff = 0
  eqn (f : O) : (∑ i, C (b i f) * subst (Q i) f.val.logSeries) =
    ∑ g : O', C (A f g) * g.val.logSeries

def seriesQ (p : Pair O → Vec O) (i : O) := taylorSeries 0 fun z => p (0,z) i

variable {b A}

theorem Solution.formal {p : Pair O → Vec O} (h : Solution b A p) : Formal b A (seriesQ p) := by
  let q (i) z := p (0,z) i
  have aq : ∀ i, AnalyticAt ℂ (q i) 0 := analyticAt_pi_iff.mp
    (h.an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
  have zq (i) : q i 0 = 0 := congrFun h.zero i
  constructor
  · intro i
    rw [seriesQ, constantCoeff_taylorSeries]
    exact zq i
  intro f
  have ht : Tendsto (fun z : ℂ => ((0,z) : Pair O)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : (fun z => ∑ i, b i f * (pfun f ∘ q i) z) =ᶠ[𝓝 0]
      fun z => ∑ g, A f g * pfun g z := by
    filter_upwards [ht.eventually h.eqn] with z hz
    simp only [lhs, zero_add] at hz
    have := congrFun hz f
    rw [Finset.sum_apply] at this
    exact this
  have eq := taylorSeries_congr he
  rw [taylorSeries_fun_sum (fun i _ => (analyticAt_const (v := b i f)).fun_mul
      ((an_pfun f).comp_of_eq (aq i) (zq i))),
    taylorSeries_fun_sum (fun g _ => (analyticAt_const (v := A f g)).fun_mul
      (an_pfun g))] at eq
  simp only [taylorSeries_const_mul, taylorSeries_comp_zero (an_pfun f) (aq _) (zq _),
    pseries] at eq
  exact eq

variable {Q Q' : O → PowerSeries ℂ}

theorem Formal.unique (h : Formal b A Q) (h' : Formal b A Q') : Q = Q' := by
  ext i n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hh (f j : O) :=
      subst_diff (h.zero j) (h'.zero j) (n := n) (fun k hk => ih k hk j) (linear f)
    have hz : ∑ j, (cf n (Q j) - cf n (Q' j)) • b j = 0 := by
      ext f
      have e := congrArg (cf n) ((h.eqn f).trans (h'.eqn f).symm)
      simp only [map_sum, coeff_C_mul] at e
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      rw [Finset.sum_apply, Pi.zero_apply, ← e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_sub, hh]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hz i)

variable [GaloisTheory]

def Equivariance (A : Matrix O O' ℂ) : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) f g, σ (A f g) = A (O.gal σ f) (O'.gal σ g)

abbrev σmap (σ : Gal(ℂ/ℚ)) := PowerSeries.map (σ : ℂ →+* ℂ)

theorem σlog (σ : Gal(ℂ/ℚ)) (f : O) :
    σmap σ f.val.logSeries = (O.gal σ f).val.logSeries := by
  ext
  rw [σmap, coeff_map, Orbit.gal_val, Newform.logSeries, Newform.logSeries, coeff_mk,
    coeff_mk, GaloisTheory.gal_a, map_div₀, map_natCast]
  rfl

theorem Formal.gal (h : Formal b A Q) (hb : ∀ i, O.Equivariant (b i))
    (hA : Equivariance A) (σ : Gal(ℂ/ℚ)) : Formal b A (σmap σ ∘ Q) := by
  have c (z : ℂ) : σmap σ (C z) = C (σ z) := map_C ..
  have s (i) (x : PowerSeries ℂ) : σmap σ (subst (Q i) x) =
      subst (σmap σ (Q i)) (σmap σ x) :=
    map_subst (HasSubst.of_constantCoeff_zero (h.zero i)) _
  constructor
  · intro i
    rw [← coeff_zero_eq_constantCoeff_apply, Function.comp_apply, σmap, coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.zero, map_zero]
  intro f
  obtain ⟨f,rfl⟩ := (O.gal σ).surjective f
  have e := congrArg (σmap σ) (h.eqn f)
  simp only [map_sum, map_mul, c, s, σlog, hb _ σ f, hA σ f] at e
  simp only [Function.comp_apply]
  rw [e]
  exact Equiv.sum_comp (O'.gal σ) (fun g => C (A (O.gal σ f) g) * g.val.logSeries)

theorem Formal.rational (h : Formal b A Q) (hb : ∀ i, O.Equivariant (b i))
    (hA : Equivariance A) (i) : Q i ∈ series rationals := by
  intro n
  apply Groups.isRationalPoint_iff.mp
  intro τ hτ
  let σ : Gal(ℂ/ℚ) := { τ with commutes' := hτ }
  have e := congrArg (cf n) (congrFun ((h.gal hb hA σ).unique h) i)
  rw [Function.comp_apply, σmap, coeff_map] at e
  exact e

/-! ### Putting it together -/

variable (fiber : FiberRelation) (q : O.IsQForm) (d : O.DiagOK)
    (gal : Equivariance A) (pres : ∀ x ∈ O'.lattice, A.mulVec x ∈ O.lattice)
include fiber q d gal pres

theorem span_all (f : O) : ∑ g, A f g • g.val.logSeries ∈ f.val.substSpan := by
  obtain ⟨b,hb⟩ := basis O
  obtain ⟨p,h⟩ := solution b A
  have fin (i) : HasFinitePrimes (seriesQ p i) :=
    finite_fiber (diag b) A.mulVecLin fiber q (fun i => d _ (hb i)) pres
      p h.an h.zero h.eqn i (h.formal.rational hb gal i)
  have sm (z : ℂ) (x : PowerSeries ℂ) : z • x = C z * x := Algebra.smul_def _ _
  simp only [sm]
  rw [← h.formal.eqn]
  refine sum_mem fun i _ => ?_
  rw [← sm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h.formal.zero i, fin i, rfl⟩)

theorem span (d' : O'.DiagOK) (f : O) (g : O') :
    A f g • g.val.logSeries ∈ f.val.substSpan := by
  let L : Vec O' →ₗ[ℂ] PowerSeries ℂ :=
    { toFun := fun a => ∑ k, (A f k * a k) • k.val.logSeries
      map_add' := by simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_assoc] }
  have h : ⊤ ≤ f.val.substSpan.comap L := by
    rw [← O'.span_equivariant, Submodule.span_le]
    intro a ha
    change O'.Equivariant a at ha
    let B := Matrix.of (fun i k => A i k * a k)
    refine span_all (A := B) fiber q d ?_ ?_ f
    · intro σ i k; simp only [B, Matrix.of_apply, map_mul, gal σ i k, ha σ k]
    · intro x hx
      rw [show B.mulVec x = A.mulVec (a*x) by
        ext; simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, Pi.mul_apply]]
      exact pres _ (d' _ ha _ hx)
  have h' : L (fun k => if k = g then 1 else 0) ∈ _ := Submodule.mem_comap.mp (h trivial)
  simpa [L, mul_ite, ite_smul] using h'

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Rigidity

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

public theorem NoMix.assemblyStep [GaloisTheory] (fiber : FiberRelation) (asd : ASDRigidity) :
    NoMix where
  diag q d _ d' A gal pres f g ne := by
    by_contra nz
    apply ne
    apply asd
    exact (Submodule.smul_mem_iff _ nz).mp (Rigidity.span (A := A) fiber q d gal pres d' f g)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
