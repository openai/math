module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Chow
import OAI.NumberTheory.Transcendence.Fields.Automorphism

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open Exponential.Siegel Filter Topology Theta
open scoped Matrix.Norms.Elementwise


section Substitution
variable {ι : Type}

def PolynomialBound (n : ℕ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ B : MultilinearMap ℂ (fun _ : Fin n => ℂ × (ι → ℂ)) ℂ,
    ∀ x, f x = B (fun _ => (1,x))

variable {n : ℕ}

lemma PolynomialBound.shift {f : (ι → ℂ) → ℂ} (h : PolynomialBound n f)
    (a : ι → ℂ) : PolynomialBound n (fun x => f (x - a)) := by
  obtain ⟨B,hB⟩ := h
  let L : ℂ × (ι → ℂ) →ₗ[ℂ] ℂ × (ι → ℂ) :=
    (LinearMap.fst ..).prod (LinearMap.snd .. - (LinearMap.fst ..).smulRight a)
  refine ⟨B.compLinearMap (fun _ => L), fun x => ?_⟩
  simp [L,hB]

/-- If fiberwise uniformly polynomial, constant evaluations in R imply
evaluations at coordinates in R are also in R. -/
lemma substitution {Ω : Type} [Finite ι] {f : Ω → (ι → ℂ) → ℂ}
    (h : ∀ ω, PolynomialBound n (f ω))
    {R : Subalgebra ℂ (Ω → ℂ)} (hf : ∀ x, (fun ω => f ω x) ∈ R)
    {g : Ω → ι → ℂ} (hg : ∀ i, (fun ω => g ω i) ∈ R) :
    (fun ω => f ω (g ω)) ∈ R := by
  classical
  cases nonempty_fintype ι
  choose B hB using h
  let z (x : ι → ℂ) (i : Option ι) := i.elim (1 : ℂ) x
  let v (i : Option ι) : ℂ × (ι → ℂ) :=
    i.elim (1,0) (fun j => (0, Pi.single j 1))
  have expn (x) : (1,x) = ∑ i, z x i • v i := by
    ext <;> simp [v,z,Fintype.sum_option,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  let b (w : Fin n → Option ι) (ω) := B ω (v ∘ w)
  have formula (x) : (fun ω => f ω x) = ∑ w, (∏ i, z x (w i)) • b w := by
    funext ω
    rw [hB,expn x,MultilinearMap.map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ =>
      (B ω).map_smul_univ (z x ∘ w) (v ∘ w)
  obtain ⟨p,hp⟩ := R.toSubmodule.subtype.exists_leftInverse_of_injective R.toSubmodule.ker_subtype
  let L := R.toSubmodule.subtype ∘ₗ p
  have interp (x) : (fun ω => f ω x) = ∑ w, (∏ i, z x (w i)) • L (b w) := by
    have e : L (fun ω => f ω x) = (fun ω => f ω x) :=
      congrArg Subtype.val (LinearMap.congr_fun hp ⟨_,hf x⟩)
    rw [← e,formula,map_sum]
    simp only [map_smul]
  have subst : (fun ω => f ω (g ω)) =
      ∑ w, (∏ i, fun ω => z (g ω) (w i)) * L (b w) := by
    funext ω
    simpa [Finset.sum_apply,Finset.prod_apply] using congrFun (interp (g ω)) ω
  rw [subst]
  refine sum_mem fun w _ => R.mul_mem (prod_mem fun i _ => ?_) (p _).property
  cases w i
  · exact R.one_mem
  · exact hg _

end Substitution

section Pole
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function on the universal cover, holomorphic after clearing poles.
Values on the pole divisor are irrelevant. -/
def Poles (d f : E → ℂ) : Prop :=
  ∀ᶠ n in (atTop : Filter ℕ), ∀ v, AnalyticAt ℂ (fun w => d w ^ n * f w) v

variable {d f : E → ℂ}

lemma poles_of_single (hd : ∀ v, AnalyticAt ℂ d v)
    (n : ℕ) (hf : ∀ v, AnalyticAt ℂ (fun w => d w ^ n * f w) v) : Poles d f := by
  filter_upwards [eventually_ge_atTop n] with m hm v
  simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] using
    ((hd v).fun_pow (m-n)).fun_mul (hf v)

lemma Poles.entire (hd : ∀ v, AnalyticAt ℂ d v) (hf : ∀ v, AnalyticAt ℂ f v) :
    Poles d f := poles_of_single hd 0 (by simpa)

def poleAlgebra (d : E → ℂ) (hd : ∀ v : E, AnalyticAt ℂ d v) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | Poles d f}
  zero_mem' := Poles.entire hd (fun _ => analyticAt_const)
  one_mem' := Poles.entire hd (fun _ => analyticAt_const)
  algebraMap_mem' _ := Poles.entire hd (fun _ => analyticAt_const)
  add_mem' {f g} hf hg := by
    change Poles d f at hf; change Poles d g at hg
    filter_upwards [hf,hg] with n hf hg v
    simpa only [Pi.add_apply,mul_add] using (hf v).fun_add (hg v)
  mul_mem' {f g} hf hg := by
    obtain ⟨n,hf'⟩ := (show Poles d f from hf).exists
    obtain ⟨m,hg'⟩ := (show Poles d g from hg).exists
    exact poles_of_single hd (n+m) (fun v => by
      simp only [Pi.mul_apply,pow_add]
      exact ((hf' v).fun_mul (hg' v)).congr (.of_forall fun _ => mul_mul_mul_comm ..))

lemma Poles.cancel (hd : ∀ v, AnalyticAt ℂ d v)
    (h : Poles d f) {g} (e : ∀ w, d w ≠ 0 → d w * g w = f w) :
    Poles d g := by
  obtain ⟨n,hn,hf⟩ := ((eventually_gt_atTop 0).and h).exists
  refine poles_of_single hd (n+1) fun v => (hf v).congr (.of_forall fun w => ?_)
  dsimp only
  rw [pow_succ,mul_assoc]
  by_cases hw : d w = 0
  · simp [hw,zero_pow hn.ne']
  · rw [e w hw]

lemma Poles.shift (h : Poles d f) (a : E) (ha : ∀ w, d (w+a) = d w) :
    Poles d (fun w => f (w+a)) := by
  filter_upwards [h] with n hn v
  simpa only [ha] using (hn _).fun_comp (show AnalyticAt ℂ (fun w => w+a) v from analyticAt_id.add analyticAt_const)

end Pole

section Descent

variable {ι : Type} [Fintype ι]
abbrev castQ (x : ι → ℚ) : ι → ℂ := fun i => x i

/-- After any field automorphism, values at rational points near 0
and directional derivative in direction w are still compatible. -/
def Compatible (w : ι → ℂ) (f : (ι → ℂ) → ℂ) : Prop :=
  DifferentiableAt ℂ f 0 ∧
  ∀ σ : Gal(ℂ/qbar), ∃ g : (ι → ℂ) → ℂ, DifferentiableAt ℂ g 0 ∧
    (∀ᶠ v in 𝓝 0, v ∈ Set.range castQ → g v = σ (f v)) ∧
    fderiv ℂ g 0 w = σ (fderiv ℂ f 0 w)

omit [Fintype ι] in
private lemma zero_rat : (0 : ι → ℂ) ∈ Set.range castQ :=
  ⟨0, funext fun _ => Rat.cast_zero⟩

private lemma unique_rat : UniqueDiffWithinAt ℂ (Set.range castQ) (0 : ι → ℂ) := by
  classical
  rw [uniqueDiffWithinAt_iff]
  refine ⟨fun v => subset_closure ?_, subset_closure zero_rat⟩
  rw [← (Pi.basisFun ℂ ι).sum_repr v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  let u := Pi.basisFun ℂ ι i
  refine mem_tangentConeAt_of_seq atTop (fun n : ℕ => (n:ℂ)+1)
    (fun n => (1 / ((n:ℂ)+1)) • u) ?_ (.of_forall fun n => ?_) ?_
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const u
  · exact ⟨Pi.single i (1/((n:ℚ)+1)), by ext j; by_cases hj : j = i <;> simp [castQ,hj,u]⟩
  · exact tendsto_const_nhds.congr (fun n => by rw [smul_smul,mul_one_div_cancel (by norm_cast),one_smul])

private lemma fix_mem (σ : Gal(ℂ/qbar)) {z : ℂ} (h : z ∈ qbar) :
    σ z = z := σ.commutes ⟨z,h⟩

variable {w : ι → ℂ} {f : (ι → ℂ) → ℂ}

namespace Compatible

omit [Fintype ι] in
lemma of_arithmetic (hd : DifferentiableAt ℂ f 0)
    (h : ∀ᶠ v in 𝓝 0, v ∈ Set.range castQ → f v ∈ qbar)
    (hw : fderiv ℂ f 0 w ∈ qbar) : Compatible w f :=
  ⟨hd, fun σ => ⟨f,hd,h.mono (fun _ hv r => (fix_mem σ (hv r)).symm), (fix_mem σ hw).symm⟩⟩

lemma arithmetic (hf : Compatible w f)
    (h : ∀ᶠ v in 𝓝 0, v ∈ Set.range castQ → f v ∈ qbar) :
    fderiv ℂ f 0 w ∈ qbar := by
  refine (Fields.fixed_iff_mem ..).mp fun σ => ?_
  obtain ⟨g,hg,hσ,he⟩ := hf.2 σ
  have eq : ∀ᶠ v in 𝓝 0, v ∈ Set.range castQ → g v = f v := by
    filter_upwards [hσ,h] with v a b r using (a r).trans (fix_mem σ (b r))
  rw [← he, unique_rat.eq hg.hasFDerivAt.hasFDerivWithinAt
    (hf.1.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr eq) (eq.self_of_nhds zero_rat))]

omit [Fintype ι]

lemma congr (hf : Compatible w f) {f'} (e : f =ᶠ[𝓝 0] f') :
    Compatible w f' := by
  refine ⟨hf.1.congr_of_eventuallyEq e.symm, fun σ => ?_⟩
  obtain ⟨g,hg,hσ,he⟩ := hf.2 σ
  rw [e.fderiv_eq] at he
  refine ⟨g,hg,?_,he⟩
  filter_upwards [e,hσ] with _ ee h r
  rw [h r,ee]

lemma const (z : ℂ) : Compatible w (fun _ => z) :=
  ⟨differentiableAt_const z, fun σ =>
    ⟨_, differentiableAt_const (σ z), .of_forall (fun _ _ => rfl), by simp⟩⟩

end Compatible

def compatibleAlgebra (w : ι → ℂ) : Subalgebra ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Compatible w f}
  zero_mem' := Compatible.const 0
  one_mem' := Compatible.const 1
  algebraMap_mem' z := Compatible.const z
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, fun σ => ?_⟩
    obtain ⟨a,d,h,e⟩ := hf.2 σ
    obtain ⟨b,d',h',e'⟩ := hg.2 σ
    refine ⟨_,d.add d',?_,?_⟩
    · filter_upwards [h,h'] with _ u v r
      simp [u r,v r]
    · rw [fderiv_add d d', fderiv_add hf.1 hg.1]
      simp [e,e']
  mul_mem' {f g} hf hg := by
    refine ⟨hf.1.mul hg.1, fun σ => ?_⟩
    obtain ⟨a,d,h,e⟩ := hf.2 σ
    obtain ⟨b,d',h',e'⟩ := hg.2 σ
    refine ⟨_,d.mul d',?_,?_⟩
    · filter_upwards [h,h'] with _ u v r
      simp [u r,v r]
    · rw [fderiv_mul d d', fderiv_mul hf.1 hg.1]
      simp [e,e',h.self_of_nhds zero_rat,h'.self_of_nhds zero_rat]

end Descent

variable {g : ℕ} {τ : Mat g} {P : Power g}

abbrev Betti (g : ℕ) := Idx g → ℂ
def zone (τ : Mat g) : Betti g →L[ℂ] Vec g :=
  (W τ).mulVecLin.toContinuousLinearMap

def side (g : ℕ) : Vec g →L[ℂ] Betti g :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Sum.elim 0 z
      map_add' := by intros; ext (_|_) <;> simp
      map_smul' := by intros; ext (_|_) <;> simp }

lemma zone_side (z : Vec g) : zone τ (side g z) = z := by
  change (Matrix.fromCols τ 1).mulVec (Sum.elim 0 z) = _
  simp [Matrix.fromCols_mulVec]

abbrev castZ (n : Integral g) : Betti g := fun i => n i

lemma zone_castZ (n : Integral g) : zone τ (castZ n) = per τ n := by
  change _ = zone τ (fun i => ((n i : ℝ) : ℂ))
  simp

lemma zone_castQ (n : Rational g) : zone τ (castQ n) = tors τ n := by
  change _ = zone τ (fun i => ((n i : ℝ) : ℂ))
  simp

def F {P : Power g} (τ : Mat g) (a : P.K) (v : Betti g) := P.F τ (zone τ v) a

lemma entire_F (h : P.Good τ) (a : P.K) (v) : AnalyticAt ℂ (F τ a) v :=
  (h.analytic_coord _ a).comp ((zone τ).analyticAt _)

lemma F_shift (h : IsSiegel τ) (a : P.K) (v n) :
    F τ a (v + castZ n) = P.autom τ n (zone τ v) * F τ a v := by
  rw [F,map_add,zone_castZ,P.F_add_per h]
  rfl

/-- Data provided by the vector extension. The `x` are fiber coordinates
and `V` identifies vertical translation with a shift on the universal cover. -/
structure Stage (τ : Mat g) {P : Power g} (b : P.K) (w : Betti g) where
  index : Type
  finite : Fintype index
  x : Betti g → (index → ℂ)
  period (v n) : x (v + castZ n) = x v
  V : (index → ℂ) →ₗ[ℂ] Betti g
  range (v) : zone τ v = 0 ↔ ∃ c, V c = v
  move (v) (h : F τ b v ≠ 0) (c) : x (v + V c) = x v + c
  pole (i) : Poles (F τ b) (fun v => x v i)
  compX (i) : Compatible w (fun v => x v i)
  compF (a : P.K) : Compatible w (fun v => F τ a v / F τ b v)

attribute [instance] Stage.finite

variable {b : P.K} {w : Betti g} {H : Betti g → ℂ}

namespace Stage
variable (s : Stage τ b w)

lemma zone_V (c) : zone τ (s.V c) = 0 := (s.range _).mpr ⟨_,rfl⟩

lemma F_V (a : P.K) (v c) : F τ a (v + s.V c) = F τ a v := by
  simp [F,s.zone_V]

variable [Analytic.SmoothChow]
include s

open MvPolynomial in
private theorem chow (h : P.Good τ) (hb : F τ b 0 ≠ 0)
    (periodic : ∀ v n, H (v + castZ n) = H v)
    (pole : Poles (F τ b) H)
    (inv : ∀ v c, H (v + s.V c) = H v) :
    Compatible w H := by
  obtain ⟨D,hd,_,_,ext⟩ := (pole.and h.chow).exists
  let f (z : Vec g) := F τ b (side g z) ^ D * H (side g z)
  have eq (v) : f (zone τ v) = F τ b v ^ D * H v := by
    obtain ⟨c,hc⟩ := (s.range (side g (zone τ v) - v)).mp (by rw [map_sub,zone_side,sub_self])
    unfold f
    rw [show side g (zone τ v) = v + s.V c by rw [hc,add_sub_cancel],s.F_V,inv]
  obtain ⟨p,hp,he⟩ := ext f ⟨fun z => (hd _).comp ((side g).analyticAt z), by
    intro z n
    rw [← zone_side (τ := τ) z,← zone_castZ,← map_add,eq,F_shift h.siegel,
      periodic,mul_pow,mul_assoc,eq]⟩
  let coords (v : Betti g) (a : P.K) := F τ a v / F τ b v
  have cp (q : MvPolynomial P.K ℂ) :
      (fun v => q.eval (coords v)) ∈ compatibleAlgebra w := by
    induction q using MvPolynomial.induction_on with
    | C => simp only [eval_C]; exact Compatible.const _
    | add _ _ ha hb => simp_rw [map_add]; exact (compatibleAlgebra w).add_mem ha hb
    | mul_X _ i ha => simp_rw [map_mul,eval_X]; exact (compatibleAlgebra w).mul_mem ha (s.compF i)
  refine Compatible.congr (cp p) ?_
  filter_upwards [(entire_F h b 0).continuousAt.eventually_ne hb] with v hv
  symm
  apply mul_left_cancel₀ (pow_ne_zero D hv)
  rw [← eq,he]
  refine AlgebraicGeometry.PSpace.hom_eval_scale hp _ _ _ (by simp) (fun i => ?_)
  rw [eval_X,eval_X]
  dsimp only [coords]
  rw [mul_div_cancel₀ _ hv]
  rfl

/-- Compatibility on universal cover by polynomial fiberwise descent. -/
theorem compatible (h : P.Good τ) (hb : F τ b 0 ≠ 0)
    (periodic : ∀ v n, H (v + castZ n) = H v)
    (vanish : ∀ v, F τ b v = 0 → H v = 0)
    (pole : Poles (F τ b) H) {N : ℕ}
    (poly : ∀ v, PolynomialBound N (fun c => H (v + s.V c))) :
    Compatible w H := by
  let f v c := H (v + s.V c)
  let g' v c := f v (c - s.x v)
  have aux (c) : (fun v => g' v c) ∈ compatibleAlgebra w := by
    apply s.chow h hb
    · intro v n
      simp only [g',f,s.period]
      rw [add_right_comm,periodic]
    · let R := poleAlgebra (F τ b) (entire_F h b)
      exact substitution (R := R) poly
        (fun d => pole.shift _ fun v => s.F_V b v d)
        (g := fun v => c - s.x v)
        (fun i => R.sub_mem (R.algebraMap_mem (c i)) (s.pole i))
    · intro v d
      simp only [g',f]
      by_cases hv : F τ b v = 0
      · rw [vanish _ (by simp only [s.F_V,hv]),vanish _ (by simp only [s.F_V,hv])]
      rw [s.move _ hv,← sub_sub,map_sub,add_assoc,add_sub_cancel]
  have result := substitution (f := g') (fun v => (poly v).shift _)
    aux (g := s.x) s.compX
  simpa [g',f] using! result

end Stage
end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
