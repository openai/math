module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XFamily
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import Mathlib.Analysis.Analytic.Uniqueness
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XEuler
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.NumberTheory.Transcendence.Geo.Smooth.Cartier
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Cartier and the exponential

Cartier follows the tangent criterion: tangent vectors lift from residue
fields to local rings by translation; at zero this is base change.

For the exponential existence proof we normalize a local additive chart
(using tangent comparison) to get an analytic exponential chart whose
derivative on regular functions has the expected translation formula.
This determines every line in the sense used to define `G.exp s`.
Indeed along the dyadic sequence at a fixed parameter, a line agrees
with a line coming from the chart just by additivity and continuity;
then comparing derivatives along that sequence identifies the two
tangent vectors.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Function Analytic Topology Filter

/-! ## Cartier -/

section
variable {k : Type} [Field k]

lemma surjective_lieMap (G : AGp (Sp k)) {R R' : Type} [CommRing R] [CommRing R']
    [IsLocalRing R] [IsLocalRing R'] {s : (Sp k).pt R} {t : (Sp k).pt R'}
    (φ : R →+* R') (hφ : Surjective φ) (e : s.map φ = t) :
    Surjective (G.lieMap φ e) := by
  intro v
  have : v ∈ Submodule.span R' (Set.range (G.extend t)) := by rw [span_extend]; trivial
  induction this using Submodule.span_induction with
  | mem x hx => obtain ⟨y,rfl⟩ := hx; exact ⟨G.extend s y, lieMap_extend ..⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ hx hy => obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy; exact ⟨_, map_add _ x y⟩
  | smul a _ _ hx => obtain ⟨x,rfl⟩ := hx; obtain ⟨a,rfl⟩ := hφ a; exact ⟨_, map_smulₛₗ _ a x⟩

theorem cartier [CharZero k] (G : AGp (Sp k)) : Smooth G.alg.π := by
  refine Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
    Scheme.Hom.SmoothAt.of_tangentMap_surjective _ x ?_
  let s := G.alg.π.pt (G.alg.X.ptOs x)
  let p : G.pt s := G.mkPt (G.alg.X.ptOs x) rfl
  let φ := G.alg.X.res x
  let q := G.map φ rfl p
  change ∀ v : TSpace q, ∃ w : TSpace p, G.alg.π.tangentMap φ rfl w = v
  intro v
  obtain ⟨v,rfl⟩ := (translate q).surjective v
  obtain ⟨w,rfl⟩ := G.surjective_lieMap (s := s) φ (G.alg.X.res_surjective x) rfl v
  exact ⟨_,(translate_lieMap φ rfl p w).symm⟩

lemma hom_ext_complex {G H : AGp (Sp k)} {f g : G ⟶ H}
    (s : (Sp k).pt ℂ) (h : ∀ x, f.pt s x = g.pt s x) : f = g := by
  have : CharZero k := RingHom.charZero s.toRingHom
  have := cartier G
  have := Smooth.isReduced G.alg.π
  exact alg_injective (SFT.Hom.ext_geom s fun x => by rw [alg_pt,alg_pt,h])

end

variable {S : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}

/-! ## Tagging a good exponential -/

structure IsExponential (e : G.Lie s →+ G.pt s) : Prop where
  iso : HolIsoAt e 0
  deriv (x : G.pt s) (f : G.alg.X.Raw) (hf : G.alg.X.RegAt x.val.support f) :
    HasFDerivAt (fun v => (x + e v).val.eval f)
      (derivRaw x f).toContinuousLinearMap 0

namespace IsExponential

variable {e : G.Lie s →+ G.pt s} (he : IsExponential e)
include he

lemma isExp : IsExp e := by
  intro v
  have hv : HasDerivAt (fun z : ℂ => z • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
  constructor
  · change ContinuousAt (e ∘ (fun z : ℂ => z • v)) 0
    refine ContinuousAt.comp ?_ hv.continuousAt
    simpa using he.iso.holAt.continuousAt
  intro a ha
  change HasDerivAt (fun z : ℂ => (e (z • v)).val.eval a) _ 0
  have := he.deriv 0 a ha
  rw [← zero_smul ℂ v] at this
  simp only [zero_add, derivRaw_zero] at this
  exact this.comp_hasDerivAt _ hv

lemma line {f : ℂ →+ G.pt s} {v : G.Lie s} (hf : IsLine f v) (z : ℂ) :
    f z = e (z • v) := by
  let d (n : ℕ) := (2:ℂ)⁻¹ ^ n
  have td : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have tf : Tendsto (fun n => f (d n * z)) atTop (𝓝 0) :=
    (by simpa using hf.cont.tendsto : Tendsto f (𝓝 0) (𝓝 0)).comp (by simpa using td.mul_const z)
  obtain ⟨g,hg,hl,hr⟩ := he.iso.exists_inverse
  have h0 := hl.self_of_nhds
  simp only [Function.comp_apply,id_eq,map_zero] at hg hr h0
  let a n := g (f (d n * z))
  have ta : Tendsto a atTop (𝓝 0) := by
    simpa only [h0,a,Function.comp_def] using hg.continuousAt.tendsto.comp tf
  have fa : ∀ᶠ n in atTop, e (a n) = f (d n * z) := tf.eventually hr
  let b n := (2:ℂ)^n • a n
  have stab : ∀ᶠ n in atTop, b (n+1) = b n := by
    have t : Tendsto (fun n => a (n+1) + a (n+1)) atTop (𝓝 0) := by
      simpa only [add_zero,Function.comp_def] using (ta.add ta).comp (tendsto_add_atTop_nat 1)
    filter_upwards [t.eventually hl, (tendsto_add_atTop_nat 1).eventually fa] with n h h'
    change g (e (a (n+1) + a (n+1))) = _ at h
    rw [map_add, h', ← map_add,
      show d (n+1) * z + d (n+1) * z = d n * z by unfold d; rw [pow_succ]; ring] at h
    change a n = a (n+1) + a (n+1) at h
    unfold b
    rw [pow_succ, mul_smul, two_smul, ← h]
  obtain ⟨m,hm⟩ := eventually_atTop.1 stab
  have sb : ∀ᶠ n in atTop, b n = b m := by
    filter_upwards [eventually_ge_atTop m] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hm n hn).trans ih
  have dne n : (2:ℂ)^n ≠ 0 := by simp
  obtain ⟨n,hb,hn⟩ := (sb.and fa).exists
  have eq : f z = e (b m) := by
    rw [← hb]
    unfold b
    rw [← show ((2^n:ℕ):ℂ) = 2^n by simp,
      Nat.cast_smul_eq_nsmul, map_nsmul, hn, ← map_nsmul, nsmul_eq_mul]
    unfold d
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel_left₀ (dne n)]
  rw [eq]
  apply congrArg e
  refine Lie.ext_regAt fun r hr => ?_
  have df : HasDerivAt (fun t => (f (t*z)).val.eval r) ((z • v).tan.raw r) 0 := by
    have := hf.deriv r hr
    rw [← zero_mul z] at this
    simpa [Function.comp_def,mul_comm] using this.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).mul_const z)
  have de : HasDerivAt (fun t : ℂ => (e (t • b m)).val.eval r) ((b m).tan.raw r) 0 :=
    (he.isExp (b m)).deriv _ hr
  have tdp : Tendsto d atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ td
      (.of_forall fun n => by simp [d])
  refine tendsto_nhds_unique (de.tendsto_slope_zero.comp tdp)
    ((df.tendsto_slope_zero.comp tdp).congr' ?_)
  filter_upwards [sb,fa] with n h h'
  simp only [Function.comp_apply, zero_add, zero_mul, map_zero, zero_smul]
  rw [← h, ← h']
  unfold b d
  rw [inv_pow, inv_smul_smul₀ (dne n)]

lemma eq : e = G.exp s := by
  ext1 v
  have h := he.line (isExp_exp ⟨e,he.isExp⟩ v) 1
  change G.exp s ((1:ℂ) • v) = _ at h
  simpa using h.symm

lemma isoAt (v : G.Lie s) : HolIsoAt e v := by
  have h : HolIsoAt (fun w => w - v) v :=
    ⟨regAt_id.sub regAt_const, fun w => w + v, regAt_id.add regAt_const,
      .of_forall fun _ => sub_add_cancel _ _, .of_forall fun _ => add_sub_cancel_right _ _⟩
  have h₂ : HolIsoAt (fun x => x + e v) (e (v-v)) :=
    ⟨regAt_id.add regAt_const, fun x => x - e v, regAt_id.sub regAt_const,
      .of_forall fun _ => add_sub_cancel_right _ _, .of_forall fun _ => sub_add_cancel _ _⟩
  refine (h₂.comp (x := v) (f := e ∘ (· - v)) (HolIsoAt.comp (g := e) (by simpa using he.iso) h)).congr ?_
  exact .of_forall fun _ => by simp

end IsExponential

/-! ## Normalization via analytic tangent comparison -/

/-- Analytic tangent to algebraic tangent. -/
def tgPt (x : G.pt s) : Tg x →ₗ[ℂ] TSpace x :=
  G.alg.π.tgToTangent (G.rawEquiv s x) ∘ₗ dHol (G.rawEquiv s) x

lemma HolEval {x : G.pt s} {f : G.alg.X.Raw} (hf : G.alg.X.RegAt x.val.support f) :
    HolAt (fun y => y.val.eval f) x :=
  (Scheme.pt.regAt_eval hf).comp (regAt_val _)

lemma tgPt_raw {x : G.pt s} {f : G.alg.X.Raw} (hf : G.alg.X.RegAt x.val.support f) (v : Tg x) :
    (tgPt x v).raw f = v.eval (fun y => y.val.eval f) := by
  refine (G.alg.π.tgToTangent_raw (dHol (G.rawEquiv s) x v) hf).trans ?_
  exact dHol_eval (regAt_rawEquiv x) v (G.alg.π.regAt_eval hf)

/-- Logarithmic tangent map. -/
def tgLie (x : G.pt s) : Tg x →ₗ[ℂ] G.Lie s :=
  (translate x).symm.toLinearMap ∘ₗ tgPt x

variable {X : Type*} [TopologicalSpace X] [Plots X] {p : X → G.pt s} {x : X}

def logDiff (p : X → G.pt s) (x : X) : Tg x →ₗ[ℂ] G.Lie s :=
  tgLie (p x) ∘ₗ dHol p x

lemma logDiff_raw (hp : HolAt p x) {y} (e : p x = y)
    {f : G.alg.X.Raw} (hf : G.alg.X.RegAt y.val.support f) (v : Tg x) :
    (translate y (logDiff p x v)).raw f = v.eval (fun z => (p z).val.eval f) := by
  subst y
  simp only [logDiff,tgLie, LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, tgPt_raw hf]
  exact dHol_eval hp v (HolEval hf)

lemma logDiff_pt (hp : HolAt p x) (f : G ⟶ H) (v : Tg x) :
    logDiff (fun z => f.pt s (p z)) x v = f.d s (logDiff p x v) := by
  apply (translate (f.pt s (p x))).injective
  refine Scheme.Hom.Tangent.ext_regAt fun r hr => ?_
  have hr' : G.alg.X.RegAt (p x).val.support (f.alg.hom.rawMap r) := by
    apply Scheme.RegAt.map
    rwa [← Scheme.pt.support_pt, alg_val]
  rw [translate_d_raw, logDiff_raw hp rfl hr',
    logDiff_raw ((regAt_pt f _).fun_comp hp) rfl hr]
  simp only [← alg_val, Scheme.pt.eval_pt]

lemma logDiff_const (y : G.pt s) (x : X) : logDiff (fun _ => y) x = 0 := by
  rw [logDiff,dHol_const,LinearMap.comp_zero]

lemma logDiff_add {q : X → G.pt s} (hp : HolAt p x) (hq : HolAt q x) (v : Tg x) :
    logDiff (fun z => p z + q z) x v = logDiff p x v + logDiff q x v := by
  have hpq := regAt_pairPt hp hq
  have := logDiff_pt hpq (copair (𝟙 G) (𝟙 G)) v
  rw [d_copair, ← logDiff_pt hpq, ← logDiff_pt hpq] at this
  simpa using this

namespace Cart

variable {T : Scheme.{0}} {u : S ⟶ T} {G' : AGp T} {t : T.pt ℂ}
  (a : Cart u G G') (e : u.pt s = t)

lemma logDiff_pt (hp : HolAt p x) (v : Tg x) :
    logDiff (fun z => a.pt e (p z)) x v = a.d e (logDiff p x v) := by
  apply (translate (a.pt e (p x))).injective
  refine Scheme.Hom.Tangent.ext_regAt fun r hr => ?_
  have hr' : G.alg.X.RegAt (p x).val.support (a.alg.hom.rawMap r) := by
    apply Scheme.RegAt.map
    rwa [← Scheme.pt.support_pt, ← a.pt_val e]
  rw [translate_d_raw, logDiff_raw hp rfl hr',
    logDiff_raw ((a.regAt_pt e _).fun_comp hp) rfl hr]
  simp only [pt_val, Scheme.pt.eval_pt]

lemma holIsoAt_pt (x : G.pt s) : HolIsoAt (a.pt e) x :=
  ⟨a.regAt_pt e x, (a.pt e).symm, a.regAt_symm_pt e _,
    .of_forall ((a.pt e).symm_apply_apply), .of_forall ((a.pt e).apply_symm_apply)⟩

end Cart

lemma holIsoAt_rawEquiv (x : G.pt s) : HolIsoAt (G.rawEquiv s) x :=
  ⟨regAt_rawEquiv x, (G.rawEquiv s).symm, regAt_rawEquiv_symm _,
    .of_forall (G.rawEquiv s).symm_apply_apply, .of_forall (G.rawEquiv s).apply_symm_apply⟩

private lemma bijective_tgLie_smooth [Smooth G.alg.π] (x : G.pt s) : Bijective (tgLie x) := by
  have h := (holIsoAt_rawEquiv x).bijective_dHol
  exact (translate x).symm.bijective.comp ((G.alg.π.bijective_tgToTangent _).comp h)

/-- Bijective analytic-to-Lie identification, by Cartier after base change. -/
lemma bijective_tgLie (x : G.pt s) : Bijective (tgLie x) := by
  let a := G.cart s.hom
  let q : (Sp ℂ).pt ℂ := ⟨𝟙 _⟩
  have e : s.hom.pt q = s := Scheme.pt.ext (Category.id_comp _)
  have := cartier (G.baseChange s.hom)
  obtain ⟨x,rfl⟩ := (a.pt e).surjective x
  apply ((a.holIsoAt_pt e x).bijective_dHol.of_comp_iff _).mp
  have he (v : Tg x) :
      tgLie (a.pt e x) (dHol (a.pt e) x v) = a.d e (tgLie x v) := by
    have := a.logDiff_pt e regAt_id v
    simp only [logDiff,dHol_id'] at this
    exact this
  rw [Function.comp_def, funext he]
  exact (a.d e).bijective.comp (bijective_tgLie_smooth x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

/-- Any additive chart admits a linear identification of its domain
with the Lie algebra recovering the exponential. -/
lemma normalizes {p : E →+ G.pt s} (hp : HolIsoAt p 0) :
    ∃ l : E ≃ₗ[ℂ] G.Lie s, IsExponential (G.exp s) ∧ ∀ v, G.exp s (l v) = p v := by
  have bij : Bijective (logDiff p 0) := (bijective_tgLie _).comp hp.bijective_dHol
  let l := ((tgModel (0:E)).symm.trans
    (LinearEquiv.ofBijective _ bij)).toContinuousLinearEquiv
  let e := p.comp l.symm.toLinearMap.toAddMonoidHom
  suffices he : IsExponential e from
    ⟨l.toLinearEquiv, he.eq ▸ he, fun v => by
      rw [← he.eq]
      exact congrArg p (l.symm_apply_apply v)⟩
  constructor
  · have h : HolIsoAt l.symm 0 :=
      .ofHomeomorph l.symm.toHomeomorph (regAt_cle l.symm) (regAt_cle l)
    exact HolIsoAt.comp (g := p) (by simpa using hp) h
  · intro x f hf
    let q (v : E) := x + p v
    let F (v : E) := (q v).val.eval f
    have hq : HolAt q 0 := regAt_const.add hp.holAt
    have hqx : q 0 = x := by simp [q]
    have hF : HolAt F 0 := (HolEval (by rwa [hqx])).comp hq
    have dF (v : E) : fderiv ℂ F 0 v = derivRaw x f (l v) := by
      rw [← tgModel_symm_eval _ hF]
      have heq : logDiff q 0 ((tgModel _).symm v) = l v := by
        unfold q
        rw [logDiff_add regAt_const hp.holAt, logDiff_const, LinearMap.zero_apply, zero_add]
        rfl
      rw [derivRaw_apply, ← heq]
      exact (logDiff_raw hq hqx hf _).symm
    have h : HasFDerivAt F (fderiv ℂ F 0) (l.symm 0) := by
      rw [map_zero]
      exact hF.analyticAt.differentiableAt.hasFDerivAt
    have eq : (fderiv ℂ F 0).comp l.symm.toContinuousLinearMap =
        (derivRaw x f).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun v => ?_
      change fderiv ℂ F 0 (l.symm v) = derivRaw x f v
      rw [dF,l.apply_symm_apply]
    rw [← eq]
    exact h.comp 0 l.symm.hasFDerivAt

lemma isExponential (G : AGp S) (s : S.pt ℂ) : IsExponential (G.exp s) := by
  let a := G.cart s.hom
  let q : (Sp ℂ).pt ℂ := ⟨𝟙 _⟩
  have e : s.hom.pt q = s := Scheme.pt.ext (Category.id_comp _)
  have := cartier (G.baseChange s.hom)
  obtain ⟨n,h,hh⟩ := exists_joint (G.baseChange s.hom) (b := fun _ => q)
    (c := (0:ℂ)) regAt_const
  let p := (a.pt e).toAddMonoidHom.comp (h 0)
  have hp : HolIsoAt p 0 := (a.holIsoAt_pt e _).comp (iso_of_joint hh)
  obtain ⟨_,he,_⟩ := normalizes hp
  exact he

lemma compact_projective (h : IsProjective G.alg.π) (s : S.pt ℂ) :
    CompactSpace (G.pt s) := by
  have := IsProjective.isProper G.alg.π
  let : CompactSpace (G.alg.pt s) := G.alg.π.compactSpace_an s
  exact (G.rawHomeo s).symm.compactSpace

/-- Pending analytic connectedness for geometric fibres. -/
def FibreConnectivity : Prop :=
  ∀ {S : Scheme.{0}} (X : SFT S), GeometricallyConnected X.π →
    ∀ s : S.pt ℂ, ConnectedSpace (X.pt s)

theorem ExpTheory.assemblyStep (hc : FibreConnectivity) : ExpTheory where
  isExp G s := (isExponential G s).isExp
  line := (isExponential _ _).line
  exp_chart v := ((isExponential _ _).isoAt v).exists_chart
  deriv_add_exp := (isExponential _ _).deriv
  cartier := AGp.cartier
  pt_ext := hom_ext_complex
  compact := compact_projective
  connected {S} {G} h s := by
    have := hc _ h s
    exact (G.rawHomeo s).symm.surjective.connectedSpace (G.rawHomeo s).symm.continuous

end OAI.NumberTheory.Transcendence.AGp

/-!
# Continuing periods and markings

The kernel points of the additive chart continue uniquely. Continue
an integral basis. Its span over ℤ remains the precise lattice:
there can be no other kernel points nearby by local uniqueness
and separatedness, and we reduce to checking on a compact cube
by periodicity.

Any desired marking is transferred via these bases.
-/


namespace OAI.NumberTheory.Transcendence.AGp

open Analytic Set Filter Topology

namespace Continuation

variable {S : Scheme.{0}} {A : AGp S}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [Plots B] [IsHolModel B] [FiniteDimensional ℂ B]
variable {b : B → S.pt ℂ} {c : B}
variable {k : ℕ} {h : ∀ t, Cn k →+ A.pt (b t)}

lemma continues (hb : HolAt b c)
    (hh : HolIsoAt (joint (fun t => h t)) (c,0)) {v}
    (hv : h c v = 0) :
    ∃ g : B → Cn k, g c = v ∧ AnalyticAt ℝ g c ∧ ∀ᶠ t in 𝓝 c, h t (g t) = 0 := by
  obtain ⟨g,hg,hl,hr⟩ := joint_inverse (global_joint h hh v)
  have he : g ⟨c,0⟩ = v := by rw [← hv]; exact hl.self_of_nhds
  rw [hv] at hg hr
  exact ⟨_,he,(hg.comp (f := fun t => (⟨t,0⟩ : Total A b)) (Total.hol_zero hb)).analyticAt.restrictScalars,
    (Total.hol_zero hb).continuousAt.tendsto.eventually hr⟩

omit [NormedSpace ℝ B] [NormedSpace ℂ B] [IsHolModel B] [FiniteDimensional ℂ B] in
lemma kernel_on_compact
    (hb : HolAt b c)
    (hh : HolIsoAt (joint (fun t => h t)) (c,0))
    {D : B → Cn k →L[ℝ] Cn k} (hd : ContinuousAt D c) (h1 : D c = 1)
    (he : ∀ᶠ t in 𝓝 c, ∀ v, h c v = 0 → h t (D t v) = 0)
    (K : Set (Cn k)) (hk : IsCompact K) :
    ∀ᶠ t in 𝓝 c, ∀ v ∈ K, h t (D t v) = 0 → h c v = 0 := by
  apply hk.eventually_forall_of_forall_eventually
  intro v _
  have tt : Tendsto (fun p : B × Cn k => p.1) (𝓝 (c,v)) (𝓝 c) := continuousAt_fst
  have th := global_joint h hh v
  have td : Tendsto (fun p => (p.1,D p.1 p.2)) (𝓝 (c,v)) (𝓝 (c,v)) := by
    simpa [h1] using (continuousAt_fst.prodMk
      ((hd.comp (x := (c,v)) continuousAt_fst).clm_apply continuousAt_snd)).tendsto
  by_cases hv : h c v = 0
  · have tu : ∀ᶠ t in 𝓝 c, IsUnit (D t) :=
      hd.tendsto.eventually (Units.isOpen.eventually_mem (by simp [h1]))
    obtain ⟨g,_,hl,_⟩ := joint_inverse th
    filter_upwards [td.eventually hl,
      (tt.prodMk_nhds tendsto_const_nhds).eventually (td.eventually hl),
      tt.eventually tu, tt.eventually he]
    rintro ⟨t,w⟩ hw hv' hu he' e
    have eq : D t w = D t v := by
      change g ⟨t,h t (D t w)⟩ = D t w at hw
      change g ⟨t,h t (D t v)⟩ = D t v at hv'
      change h t (D t w) = 0 at e
      have ee : h t (D t v) = 0 := he' v hv
      calc
        _ = g ⟨t,h t (D t w)⟩ := hw.symm
        _ = D t v := by rw [e, ← ee, hv']
    have li : Function.LeftInverse ⇑(Ring.inverse (D t)) (D t) :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
    obtain rfl := li.injective eq
    exact hv
  · obtain ⟨U,V,ou,ov,hU,hV,hD⟩ :=
      A.alg.π.isSeparatedMap_pt (h c v).val (0 : A.pt (b c)).val
        ((pt.property _).trans (pt.property _).symm) (fun e => hv (pt.ext e))
    filter_upwards [
      ((joint_hol_iff.mp th.holAt).val.continuousAt.tendsto.comp td).eventually
        (ou.eventually_mem hU),
      ((PtAt.zero A hb).val.continuousAt.tendsto.comp tt).eventually (ov.eventually_mem hV)]
      with p hp hq e
    change (h p.1 (D p.1 p.2)).val ∈ U at hp
    rw [e] at hp
    exact (Set.disjoint_left.mp hD hp hq).elim

lemma deform (hb : HolAt b c)
    (hh : HolIsoAt (joint (fun t => h t)) (c,0))
    {ι : Type} [Fintype ι] (e : (ι → ℝ) ≃L[ℝ] Cn k)
    (he : ∀ x, h c (e x) = 0 ↔ ∃ z : ι → ℤ, (fun i => (z i : ℝ)) = x) :
    ∃ D : B → Cn k →L[ℝ] Cn k,
      AnalyticAt ℝ D c ∧ D c = 1 ∧
      ∀ᶠ t in 𝓝 c, ∀ v, h t (D t v) = 0 ↔ h c v = 0 := by
  classical
  let vec (i : ι) := e (Pi.single i 1)
  have hz (i : ι) : h c (vec i) = 0 :=
    (he _).mpr ⟨Pi.single i 1, funext fun j => by simp [Pi.single_apply]⟩
  choose g hg ha hker using fun i => continues hb hh (hz i)
  let l (i : ι) := ContinuousLinearMap.smulRightL ℝ (Cn k) (Cn k)
    ((ContinuousLinearMap.proj i).comp e.symm.toContinuousLinearMap)
  let D (t : B) := ∑ i, l i (g i t)
  have De t x : D t (e x) = ∑ i, x i • g i t := by simp [D, l]
  have hd : AnalyticAt ℝ D c :=
    Finset.analyticAt_fun_sum _ fun i _ => ((l i).analyticAt _).comp (ha i)
  have h1 : D c = 1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [De]
    change _ = e x
    simp_rw [hg, vec, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  have hk : ∀ᶠ t in 𝓝 c, ∀ v, h c v = 0 → h t (D t v) = 0 := by
    filter_upwards [eventually_all.mpr hker] with t ht v hv
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨z,rfl⟩ := (he _).mp hv
    simp_rw [De, Int.cast_smul_eq_zsmul, map_sum, map_zsmul, ht, smul_zero, Finset.sum_const_zero]
  refine ⟨D,hd,h1,?_⟩
  filter_upwards [hk,kernel_on_compact hb hh hd.continuousAt h1 hk
    (e '' Icc 0 1) (isCompact_Icc.image e.continuous)] with t ht hc v
  refine ⟨?_, ht v⟩
  obtain ⟨x,rfl⟩ := e.surjective v
  let y i := Int.fract (x i)
  let z i := (⌊x i⌋ : ℝ)
  have hx : y + z = x := funext fun i => Int.fract_add_floor _
  have hz' : h c (e z) = 0 := (he _).mpr ⟨_,rfl⟩
  rw [← hx, map_add, map_add, map_add, map_add, hz', ht _ hz', add_zero, add_zero]
  exact hc _ ⟨y,⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩,rfl⟩

variable {n : Type} [Fintype n]

/-- A marking observed both via exponential coordinates and via the complex structure. -/
def Encodes {s : S.pt ℂ} (m : A.Mark s n)
    (coord : (n → ℝ) → A.alg.X.pt ℂ) (j : n → n → ℝ) : Prop :=
  (∀ v, (A.exp _ (m.real v)).val = coord v) ∧ (fun i k => m.J i k) = j

section

variable (e : (n → ℝ) ≃L[ℝ] Cn k)

private def matrix (D : Cn k →L[ℝ] Cn k) (i j : n) : ℝ := by
  classical
  exact e.symm (Ring.inverse D (Complex.I • D (e (Pi.single j 1)))) i

omit [NormedSpace ℂ B] [Plots B] [IsHolModel B] [FiniteDimensional ℂ B] in
private lemma matrix_analytic {D : B → Cn k →L[ℝ] Cn k}
    (ha : AnalyticAt ℝ D c) (hd : IsUnit (D c)) :
    AnalyticAt ℝ (fun t => matrix e (D t)) c := by
  classical
  have hv : AnalyticAt ℝ (fun t => Ring.inverse (D t)) c :=
    (analyticAt_inverse hd.unit).comp_of_eq ha rfl
  refine AnalyticAt.pi (f := fun i t => matrix e (D t) i) fun i =>
    AnalyticAt.pi (f := fun j t => matrix e (D t) i j) fun j => ?_
  let I : Cn k →L[ℝ] Cn k := Complex.I • (ContinuousLinearMap.id ℝ _)
  have hv₁ : AnalyticAt ℝ (fun t => Complex.I • D t (e (Pi.single j 1))) c :=
    (I.analyticAt _).comp (f := fun t => D t (e (Pi.single j 1)))
      (((ContinuousLinearMap.apply ℝ (Cn k) (e (Pi.single j 1))).analyticAt _).comp ha)
  exact ((ContinuousLinearMap.proj i).analyticAt _).comp ((e.symm.analyticAt _).comp
    (((ContinuousLinearMap.apply ℝ _).analyticAt_bilinear _).comp (hv₁.prod hv)))

private lemma encodes {s : S.pt ℂ} (m : A.Mark s n) {D : Cn k →L[ℝ] Cn k}
    (hd : IsUnit D) (l : Cn k ≃ₗ[ℂ] A.Lie s) (hl : ∀ x, m.real x = l (D (e x)))
    (p : Cn k → A.pt s) (hp : ∀ v, A.exp s (l v) = p v) :
    Encodes m (fun x => (p (D (e x))).val) (matrix e D) := by
  classical
  refine ⟨fun x => by rw [hl,hp], funext fun i => funext fun j => ?_⟩
  have h (x) : e.symm (Ring.inverse D (Complex.I • D (e x))) = m.J.mulVec x := by
    apply m.real.injective
    rw [m.i,hl,e.apply_symm_apply,hl,← map_smul l]
    congr 1
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel D hd) _
  unfold matrix
  rw [h]
  simp

end

private def unitEquiv {D : Cn k →L[ℝ] Cn k} (hd : IsUnit D) :
    Cn k ≃ₗ[ℝ] Cn k where
  __ := D.toLinearMap
  invFun v := Ring.inverse D v
  left_inv := DFunLike.congr_fun (Ring.inverse_mul_cancel D hd)
  right_inv := DFunLike.congr_fun (Ring.mul_inverse_cancel D hd)

/-- Extend in Euclidean parameters, observing both periods and complex structure. -/
lemma extend_encoded [ExpTheory] (hA : A.AbVar) (hb : HolAt b c) (m : A.Mark (b c) n) :
    ∃ (P : B → (n → ℝ) → A.alg.X.pt ℂ) (J : B → n → n → ℝ),
      Encodes m (P c) (J c) ∧ AnalyticAt ℝ J c ∧
      ∀ᶠ t in 𝓝 c,
        (∀ x, ContinuousAt (fun p : B × (n → ℝ) => P p.1 p.2) (t,x)) ∧
        ∃ m' : A.Mark (b t) n,
          Encodes m' (P t) (J t) ∧ (m.Integral → m'.Integral) := by
  have := hA.smooth
  obtain ⟨k,h,hh⟩ := exists_joint A hb
  obtain ⟨l₀,_,hl₀⟩ := normalizes (iso_of_joint (f := fun t => ⇑(h t)) hh)
  obtain ⟨r,hr⟩ := hA.exists_mark (b c)
  let e := (m.real.trans (l₀.symm.restrictScalars ℝ)).toContinuousLinearEquiv
  let i := (r.real.trans (l₀.symm.restrictScalars ℝ)).toContinuousLinearEquiv
  have he (x) : l₀ (e x) = m.real x := l₀.apply_symm_apply _
  have hi (x) : l₀ (i x) = r.real x := l₀.apply_symm_apply _
  obtain ⟨D,ha,hc,hD⟩ := deform hb hh i fun x => by
    rw [← hl₀,hi]
    exact hr x
  have hu : IsUnit (D c) := hc.symm ▸ isUnit_one
  refine ⟨fun t x => (h t (D t (e x))).val, _,
    encodes e m hu l₀ (by intro; simp [hc,he]) (h c) hl₀,
    matrix_analytic e ha hu, ?_⟩
  filter_upwards [hD, ha.continuousAt.tendsto.eventually (Units.isOpen.eventually_mem hu),
    ha.eventually_analyticAt, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hh.eventually]
    with t ht hut hat hht
  dsimp only [id_eq] at hht
  constructor
  · intro x
    have hd := (hat.continuousAt.comp (x := (t,x)) continuousAt_fst).clm_apply
      (e.continuous.continuousAt.comp continuousAt_snd)
    have hh' := (joint_hol_iff.mp (global_joint h hht (D t (e x))).holAt).val
    exact hh'.continuousAt.comp (x := (t,x)) (continuousAt_fst.prodMk hd)
  obtain ⟨l,_,hl⟩ := normalizes (iso_of_joint (f := fun t => ⇑(h t)) hht)
  let p := (e.toLinearEquiv.trans (unitEquiv hut)).trans (l.restrictScalars ℝ)
  have hp x : p x ∈ A.lattice (b t) ↔ m.real x ∈ A.lattice (b c) := by
    change A.exp _ (l (D t (e x))) = 0 ↔ A.exp _ (m.real x) = 0
    rw [hl,ht,← hl₀,he]
  refine ⟨⟨p,fun x => ?_⟩, encodes e _ hut l (fun _ => rfl) (h t) hl,
    fun hm x => (hp x).trans (hm x)⟩
  simp only [← m.mem x, mem_latticeQ, ← map_nsmul, hp]

end Continuation

open Continuation

private theorem extend_on_chart [ExpTheory]
    {B : Scheme.{0}} {S : SFT B} {b : B.pt ℂ}
    {n : Type} [Fintype n] {A : AGp S.X} (hA : A.AbVar)
    {k : ℕ} (φ : Chart (Cn k) (S.pt b)) (c : Cn k) (hc : c ∈ φ.source)
    (m : A.Mark (φ c).val n)
    (V : Set (S.pt b)) (hV : V ∈ 𝓝 (φ c)) :
    ∃ (U : Set (S.pt b)) (p : φ c ∈ U) (d : Moving A U n), U ⊆ V ∧
      IsOpen U ∧ IsPathConnected U ∧ d.mark ⟨φ c,p⟩ = m ∧
      (m.Integral → ∀ x, (d.mark x).Integral) := by
  obtain ⟨P,J,hc0,hJ,hp⟩ := extend_encoded hA (φ.regAt hc).subtype_val m
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((φ.open_source.eventually_mem hc).and
      (((φ.continuousAt hc).tendsto.eventually (eventually_mem_set.mpr hV)).and
        (hJ.eventually_analyticAt.and hp)))
  let W := Metric.ball c r
  let U := φ '' W
  have hsource : W ⊆ φ.source := fun _ ht => (hb ht).1
  have htarget : U ⊆ φ.target := by
    rintro _ ⟨t,ht,rfl⟩
    exact φ.map_source (hsource ht)
  have hpre : MapsTo φ.symm U W := by
    rintro _ ⟨t,ht,rfl⟩
    rwa [φ.left_inv (hsource ht)]
  have h0 : φ c ∈ U := ⟨_,Metric.mem_ball_self hr,rfl⟩
  let x0 : U := ⟨φ c,h0⟩
  have hw : IsPathConnected W :=
    (convex_ball _ _).isPathConnected ⟨_,Metric.mem_ball_self hr⟩
  have (x : U) :
      ∃ m' : A.Mark x.val.val n,
        Encodes m' (P (φ.symm x.val)) (J (φ.symm x.val)) ∧
        (m.Integral → m'.Integral) ∧
        (x = x0 → HEq m' m) := by
    by_cases hx : x = x0
    · subst x
      exact ⟨m,by simpa [x0,φ.left_inv hc],fun h => h, fun _ => HEq.rfl⟩
    rcases x with ⟨_,t,ht,rfl⟩
    obtain ⟨m',hm',hi⟩ := (hb ht).2.2.2.2
    exact ⟨m', by simpa [φ.left_inv (hsource ht)], hi, fun e => (hx e).elim⟩
  choose d hd hi hd0 using this
  refine ⟨U,h0,⟨d, ?_, ?_, ?_⟩,
    image_subset_iff.mpr (fun _ ht => (hb ht).2.1),
    φ.isOpen_image_of_subset_source Metric.isOpen_ball hsource,
    hw.image' (φ.continuousOn.mono hsource), eq_of_heq (hd0 x0 rfl),
    fun hm x => hi x hm⟩
  · rw [funext (fun p : U × (n → ℝ) => (hd p.1).1 p.2)]
    refine continuous_iff_continuousAt.mpr fun p =>
      ((hb (hpre p.1.property)).2.2.2.1 p.2).comp (x := p)
        (f := fun q : U × (n → ℝ) => (φ.symm q.1.val, q.2)) ?_
    exact ((φ.symm.continuousAt (htarget p.1.property)).comp (x := p) (f := Subtype.val ∘ Prod.fst)
      (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk continuousAt_snd
  · intro i j
    have hj : Continuous (fun x => fun i j => (d x).J i j) := by
      rw [funext (fun x => (hd x).2)]
      exact continuous_iff_continuousAt.mpr fun x =>
        (hb (hpre x.property)).2.2.1.continuousAt.comp
          (f := fun x : U => φ.symm x.val) (x := x)
          ((φ.symm.continuousAt (htarget x.property)).comp continuous_subtype_val.continuousAt)
    exact continuous_pi_iff.mp (continuous_pi_iff.mp hj i) j
  · intro E _ _ f hf x hx y
    rw [(hd y).2]
    have ha : AnalyticOnNhd ℝ (f ∘ J) W := fun t ht => (hf _).comp (hb ht).2.2.1
    refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (hpre x.property) ?_ (hpre y.property)
    obtain ⟨s,hs,hsub⟩ := (mem_nhds_subtype U x _).mp hx
    rw [← φ.right_inv (htarget x.property)] at hs
    filter_upwards [(φ.continuousAt (hsource (hpre x.property))) hs,
      Metric.isOpen_ball.eventually_mem (hpre x.property)] with t ht htw
    let z : U := ⟨φ t,⟨_,htw,rfl⟩⟩
    have he : f (fun i j => (d z).J i j) = 0 := @hsub z ht
    rw [(hd z).2] at he
    change f (J t) = 0
    simpa only [z,φ.left_inv (hsource htw)] using he

theorem FamilyTheory.assemblyStep [ExpTheory] : FamilyTheory where
  extend {B S} _ {b n} _ {A} hA s m V hV := by
    obtain ⟨k,φ,hs⟩ : ∃ k, ∃ φ : Chart (S.pt b) (Cn k), s ∈ φ.source :=
      ⟨_,(S.π.smoothAt _).exists_anChart (x := s)⟩
    obtain ⟨c,hc,rfl⟩ : ∃ c ∈ φ.symm.source, φ.symm c = s :=
      ⟨_,φ.map_source hs,φ.left_inv hs⟩
    exact extend_on_chart hA φ.symm c hc m V hV

end OAI.NumberTheory.Transcendence.AGp
