module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Horizontal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.JetExtension
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp
import OAI.NumberTheory.Transcendence.MixedTate.AV.LineChow
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Jet connection on the Lie algebra

On Lie A we now have 1-forms t from exponentiating a Lie lift to
Lie E (jet extension). The curvature is periodic, thus constant;
by our choice of lift, it is zero at zero. Consequently we have a
horizontal frame p on Lie A. Its period multipliers are described
directly by the lattice in Lie E.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {k : Type} [Field k] {A : AGp (Sp k)} {s : (Sp k).pt ℂ}

lemma dLog_exp [ExpTheory] {u : A.alg.X.Rawˣ} {z : A.Lie s}
    (hu : A.alg.X.RegAt (A.exp s z).val.support u) :
    DLog (fun y => (A.exp s y).val.evalU u)
      (logDerivRaw (A.exp s z) u).toContinuousLinearMap z := by
  unfold DLog
  convert! hasFDerivAt_exp z u hu using 1
  ext v
  exact mul_logDerivRaw _ _ _

lemma coEval_exp [ExpTheory] (v : A.coLie.Lie s) :
    A.coEval s (A.coLie.exp s v) = A.coDiff s v := by
  apply (A.coBasis s).ext
  intro i
  rw [coEval_coBasis,coDiff_coBasis,VectorCoords.val_exp]

def coBuild (A : AGp (Sp k)) (s : (Sp k).pt ℂ) :
    (Fin A.dim → ℂ) →L[ℂ] A.Lie s →L[ℂ] ℂ :=
  (((A.coBasis s).constr ℂ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

namespace JetExtension

variable {L : A.alg.X.Line} (J : A.JetExtension L)
    {u : A.alg.X.Rawˣ} {z : A.Lie s}

/-- 1-form on Lie A from exponentiating a lift. -/
def τ (u : A.alg.X.Rawˣ) (z : A.Lie s) : A.Lie s →L[ℂ] ℂ :=
  (J.t u (J.E.exp s (J.lift s z))).toContinuousLinearMap

lemma τ_eq (u : A.alg.X.Rawˣ) :
    J.τ (s := s) u = A.coBuild s ∘ (fun z i =>
      (J.E.exp s (J.lift s z)).val.eval (J.raw u i)) := by
  funext z
  apply ContinuousLinearMap.coe_injective
  apply (A.coBasis s).ext
  intro i
  change J.t _ _ _ = (A.coBasis s).constr ℂ _ _
  rw [Module.Basis.constr_basis,← eval_raw]

variable [ExpTheory]

lemma analytic_τ (hu : L.RegAt (A.exp s z).val.support u.val) : AnalyticAt ℂ (J.τ u) z := by
  rw [J.τ_eq]
  apply ((A.coBuild s).analyticAt _).comp
  apply analyticAt_pi_iff.mpr
  intro i
  exact (analyticAt_exp _ _ (J.reg_raw (by simpa using hu) i)).comp
    ((J.lift s).toContinuousLinearMap.analyticAt z)

/-- Derivative of the form vanishes at the origin in our chosen frame. -/
lemma deriv_τ_zero (s : (Sp k).pt ℂ) : HasFDerivAt (𝕜 := ℂ) (J.τ (s := s) J.a) 0 0 := by
  rw [J.τ_eq]
  have hd : HasFDerivAt (𝕜 := ℂ) (fun z i =>
      (J.E.exp s (J.lift s z)).val.eval (J.raw J.a i)) 0 0 := by
    rw [hasFDerivAt_pi']
    intro i
    have e := hasFDerivAt_exp (J.lift s 0) (J.raw J.a i)
      (by simpa using J.raw_base i s)
    convert! e.comp 0 (J.lift s).toContinuousLinearMap.hasFDerivAt using 1
    ext v
    simp [← ret_apply]
  simpa using (A.coBuild s).hasFDerivAt.comp 0 hd

def connection (s : (Sp k).pt ℂ) : LineConnection (A.Lie s) (A.alg.X.Rawˣ) where
  U u := {z | L.RegAt (A.exp s z).val.support u.val}
  isOpen u := by
    have hc : Continuous (fun z => (A.exp s z).val.support) :=
      Scheme.pt.continuous_support.comp (continuous_val.comp (continuous_exp ..))
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U,hz,hU⟩ := LineBundle.RegAt.exists_regOn hz
    exact (hc.continuousAt.eventually (U.isOpen.eventually_mem hz)).mono (fun _ hy => hU hy)
  cover z := L.exists_frame' _
  a u z := (A.exp s z).val.evalU u
  t := J.τ
  analytic := J.analytic_τ
  glue := by
    intro z u v hu hv
    simp only [← map_div, τ, ← map_sub, J.change, pt_exp, p_lift]
    exact dLog_exp (reg_ratio hv hu)

lemma curvature_zero (v w : A.Lie s) : (J.connection s).curvature v w 0 = 0 := by
  have ha : (0 : A.Lie s) ∈ (J.connection s).U J.a := by
    change L.RegAt _ _
    simpa using J.frame_zero s
  rw [(J.connection s).curvature_eq ha, show (J.connection s).t = J.τ from rfl,
    (J.deriv_τ_zero s).fderiv]
  simp

/-- Shift map: periods in Lie E are (v, -κ(v)). -/
def κ (s : (Sp k).pt ℂ) : A.lattice s →+ (A.Lie s →ₗ[ℂ] ℂ) :=
  .mk' (fun v => - J.ret s (J.vec.liftZ s v)) (by intro x y; simp only [map_add,Submodule.coe_add,neg_add])

lemma liftZ_formula (v : A.lattice s) :
    (J.vec.liftZ s v).val = J.lift s v - J.i.d s ((A.coDiff s).symm (J.κ s v)) := by
  have hp : J.p.d s (J.vec.liftZ s v) = v := J.vec.d_liftZ v
  change _ = _ - J.i.d s ((A.coDiff s).symm (-J.ret s (J.vec.liftZ s v)))
  simpa only [hp,map_neg,sub_neg_eq_add] using (J.decomp (J.vec.liftZ s v).val).symm

lemma κ_dZ (w : J.E.lattice s) :
    J.κ s (J.p.dZ s w) = - J.ret s w := by
  change - J.ret s (J.vec.liftZ s (J.vec.p.dZ s w)) = _
  rw [J.vec.liftZ_dZ]

lemma exp_lift (v : A.lattice s) :
    J.E.exp s (J.lift s v) = J.i.pt s (A.coLie.exp s ((A.coDiff s).symm (J.κ s v))) := by
  rw [pt_exp,← sub_eq_zero,← map_sub, ← J.liftZ_formula]
  exact (J.vec.liftZ s v).property

lemma shift (v : A.lattice s) :
    (J.connection s).Shift v (J.κ s v).toContinuousLinearMap where
  domain {u x} := by simp [connection]
  frame u x := by simp [connection]
  translate u x := by
    change J.τ _ _ = J.τ _ _ + _
    rw [τ,map_add,map_add,J.exp_lift,action,coEval_exp,
      LinearEquiv.apply_symm_apply,map_add, τ]

lemma flat (h : A.AbVar) (v w z : A.Lie s) : (J.connection s).curvature v w z = 0 := by
  rw [← J.curvature_zero v w]
  exact eq_periodic h ((J.connection s).differentiable_curvature v w)
    (fun x y hy => (J.shift ⟨y,hy⟩).curvature v w x) z 0

lemma lineHol {p : A.Lie s → ℂˣ} (hp : ∀ z, (J.connection s).Horizontal p z)
    (z : A.Lie s) : LineHol A.alg L (A.expAlg s) p z := by
  obtain ⟨u,hu⟩ := (J.connection s).cover z
  have hu' : L.RegAt (A.expAlg s z).val.support u.val := hu
  rw [LineHol.frame_iff (hol_expAlg z) hu']
  apply regAt_complexUnits_iff.mpr
  apply holAt_iff.mpr
  apply analyticAt_iff.mpr
  filter_upwards [((J.connection s).isOpen u).mem_nhds hu] with y hy
  exact (hp y u hy).has.differentiableAt

/-- A holomorphic frame with multipliers given by the jet periods. -/
lemma exists_frame (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ p, (∀ z, LineHol A.alg L (A.expAlg s) p z) ∧ p 0 = 1 ∧
      ∀ z (v : A.lattice s), p (z+v) = p z * p v * expU (J.κ s v z) := by
  obtain ⟨p,hp,hp₀⟩ := (J.connection s).exists_horizontal (J.flat h)
  exact ⟨p,J.lineHol hp,hp₀,fun z v => (J.shift v).horizontal hp hp₀ z⟩

end JetExtension
end OAI.NumberTheory.Transcendence.AGp
