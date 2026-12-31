module

public import OAI.NumberTheory.Langlands.Harmonic.Kernel
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Divisor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Sigma

/-!
# Weights on the model and complexified divisors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open LinearAlgebra.Langlands

open CompactlySupported HeckeLFunctions Arena PTensor Schatten

variable {K : Type} [Group K] [TopologicalSpace K]
variable {Y : Type} [TopologicalSpace Y] (H : Harmonic K)

/-- Weight of a model class in degree two. -/
def wtR (n : ℕ) : H.R n →L[ℂ] CWeight n H :=
  (ContinuousLinearMap.pi H.oneCoord).prod (ContinuousLinearMap.pi fun p =>
    (- (2 : ℂ)⁻¹) • ((ContinuousLinearMap.restrictScalarsL ℂ _ _ _ _).comp
      (H.mixedAct.comp (H.twoCoord p))))

lemma wtR_fst {n} (x) (i) : (H.wtR n x).1 i = H.oneCoord i x := rfl

lemma wtR_snd {n} (x) (p) :
    (H.wtR n x).2 p = (- (2 : ℂ)⁻¹) • (H.mixedAct (H.twoCoord p x)).restrictScalars ℝ := rfl

private lemma half_inj {x y : H →L[ℂ] H}
    (h : (- (2 : ℂ)⁻¹) • x.restrictScalars ℝ = (- (2 : ℂ)⁻¹) • y.restrictScalars ℝ) :
    x = y := by
  have he := smul_right_injective (H →L[ℝ] H)
    (by norm_num : (- (2 : ℂ)⁻¹) ≠ 0) h
  exact ContinuousLinearMap.ext fun z => DFunLike.congr_fun he z

lemma wtR_inj [Nontrivial H] (t : H.MixedTrace) {n x y}
    (hx : (H.R n).gr.Homog 2 x) (hy : (H.R n).gr.Homog 2 y)
    (h : H.wtR n x = H.wtR n y) : x = y := by
  rw [← H.realize_observe hx, ← H.realize_observe hy]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun p => t.injective (half_inj H ?_))
  · exact congrArg (fun w => w.1 i) h
  · exact congrArg (fun w => w.2 p) h

section

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ) (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) {P : Permission (TimeGroup K)}

/-- Weight of a divisor profile, in restricted coordinates. -/
def wtPC : P.DvsC Y →ₗ[ℂ] CWeight P.n H :=
  Weight.restr.toLinearMap.comp (Complexif.map (wtP H d₀ P))

lemma wtPC_apply (h : P.DvsC Y) :
    H.wtPC d₀ h = Weight.restr (Complexif.map (wtP H d₀ P) h) := rfl

lemma wtPC_fst (hd : ∀ f, d (ccOfReal f) = d₀ f) (h : P.DvsC Y) (i) :
    (H.wtPC d₀ h).1 i = charge d i h := by
  have hr (v : P.Dvs Y) : (H.wtPC d₀ (Complexif.incl v)).1 i = charge d i (Complexif.incl v) := by
    rw [wtPC_apply,Weight.restr_fst, Complexif.map_re,Complexif.incl_re,
      Complexif.map_im,Complexif.incl_im,map_zero]
    change Complex.ofReal ((wtP H d₀ P v).1 i) = _
    simp [wtP_fst, charge_apply, Permission.vertexC_apply, Permission.edgeC_apply, hd,
      graphMu_ofReal,graphNu_ofReal, apply_ite (Complex.ofReal)]
  rw [← Complexif.re_add_im h]
  simp [hr]

lemma wtPC_snd (h : P.DvsC Y) (p) :
    (H.wtPC d₀ h).2 p =
      (- (2 : ℂ)⁻¹) • (graphOp H (P.edgeC Y p h)).restrictScalars ℝ := by
  rw [wtPC_apply,Weight.restr_snd,Complexif.map_re,Complexif.map_im,wtP_snd,wtP_snd,
    Permission.edgeC_apply,map_add,map_smul,graphOpR_eq,graphOpR_eq]
  ext x
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars']
  module

lemma kernel_iff_weight (hd : ∀ f, d (ccOfReal f) = d₀ f) {x : H.R P.n}
    (hx : (H.R P.n).gr.Homog 2 x) (h : P.DvsC Y) :
    H.Kernel d h x ↔ H.wtR P.n x = H.wtPC d₀ h := by
  constructor
  · intro k
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · rw [wtR_fst, wtPC_fst _ _ _ hd,k.vertex]
    · rw [wtR_snd,wtPC_snd,k.edge]
  · intro k
    refine ⟨hx, fun i => ?_, fun p => half_inj H ?_⟩
    · rw [← wtR_fst,k, wtPC_fst _ _ _ hd]
    · rw [← wtR_snd,k,wtPC_snd]

lemma wt_match (t : Complexif (Tens P.n H)) (h : P.DvsC Y) :
    wtTC H.quat t = H.wtPC d₀ h ↔
      wtT H.quat t.re = wtP H d₀ P h.re ∧ wtT H.quat t.im = wtP H d₀ P h.im := by
  change Weight.restr (Complexif.mapL (wtT H.quat) t) =
    Weight.restr (Complexif.map (wtP H d₀ P) h) ↔ _
  constructor
  · intro e
    have u : Complexif.mapL (wtT H.quat) t = Complexif.map (wtP H d₀ P) h := by
      refine Weight.restr_inj H.quat ?_ ?_ ?_ ?_ e
      · exact wtT_commutes _ t.re
      · exact wtT_commutes _ t.im
      · exact wtP_commutes H d₀ P h.re
      · exact wtP_commutes H d₀ P h.im
    exact ⟨congrArg Complexif.re u,congrArg Complexif.im u⟩
  · rintro ⟨a,b⟩
    exact congrArg _ (Complexif.ext a b)

end

variable {n : ℕ}

private lemma sigma_single (i : Fin n) (u v) :
    wtTC H.quat ((legQuat H.quat n).sigma (Legs.single ℂ i u) (Legs.single ℂ i v)) =
      H.wtR n (H.formR i u * H.formR i v) := by
  rw [formR_mul]
  refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
  · rw [wtTC_sigma_fst,wtR_fst]
    by_cases h : j = i <;> simp [Legs.single_apply,oneCoord_e,h,@eq_comm _ i j]
  · ext z
    rw [wtTC_sigma_snd,wtR_snd,map_smul,twoCoord_e]
    by_cases h : p.i = i
    · subst i; simp [Legs.single_apply,p.ne.symm]
    · simp [Legs.single_apply,h]

private lemma sigma_pair (r : PairIdx n) (u v) :
    wtTC H.quat ((legQuat H.quat n).sigma (Legs.single ℂ r.i u) (Legs.single ℂ r.j v)) =
      H.wtR n (H.formR r.i u * H.formR r.j v) := by
  rw [← H.mixed_tmul r]
  refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
  · rw [wtTC_sigma_fst,wtR_fst,oneCoord_mixed]
    by_cases h : j = r.i <;> simp [Legs.single_apply,r.ne,h]
  · ext z
    rw [wtTC_sigma_snd,wtR_snd,twoCoord_mixed]
    by_cases h : r = p
    · subst r
      simp [Legs.single_apply,p.ne,p.ne.symm,mixedAct_tmul,H.quat.omega_swap u z]
    rw [ite_eq_right h]
    have ne : ¬(r.i = p.i ∧ r.j = p.j) := fun e => h (PairIdx.ext e.1 e.2)
    have := r.lt; have := p.lt
    have : (p.i ≠ r.i ∧ p.i ≠ r.j) ∨ (p.j ≠ r.i ∧ p.j ≠ r.j) := by omega
    rcases this with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Legs.single_apply,hi,hj]

lemma wt_sigma (i j : Fin n) (u v) :
    wtTC H.quat ((legQuat H.quat n).sigma (Legs.single ℂ i u) (Legs.single ℂ j v)) =
      H.wtR n (H.formR i u * H.formR j v) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact H.sigma_pair ⟨i,j,h⟩ u v
  · exact H.sigma_single ..
  · rw [QuatStr.sigma_swap,H.formR_swap,map_neg,map_neg]
    exact congrArg Neg.neg (H.sigma_pair ⟨j,i,h⟩ v u)

end OAI.NumberTheory.Langlands.Harmonic
