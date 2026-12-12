module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Puiseux
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.Analysis.MatrixDerivatives
import OAI.Analysis.MatrixCalculus
import all OAI.NumberTheory.Transcendence.IteratedPeriods.UniformDefiningTensors

/-!
# Analyticity of Hodge loci

As in IteratedPeriods.AnalyticHodgeFlags. Use a local filtered frame:
in RSys coordinates, W and 'FdR' each locally constant.
The operations are adapted from Sheen and W_eval in IteratedPeriods.UniformDefiningTensors.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods
namespace Swell

open MatrixAnalytic Groups Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {B n : Type} [Fintype B] [DecidableEq n] [Fintype n]
variable {x : B → ℂ}

@[expose] public def Foam (M : (B → ℂ) → MHS n) (x : B → ℂ) : Prop :=
  (∀ᶠ y in 𝓝 x, (M y).W = (M x).W) ∧
  ∀ v, ∃ f : (B → ℂ) → n → ℂ, AnalyticAt ℂ f x ∧
    ∀ᶠ y in 𝓝 x, v ∈ (M y).F 0 ↔ f y = 0

public lemma foam_cut {M : (B → ℂ) → MHS n}
    (h : ∀ e : TensorExpr, Foam (fun y => (M y).eval e) x) {S} (m : S ∈ loci M) :
    ∃ (I : Type) (_ : Fintype I) (f : (B → ℂ) → I → ℂ),
      AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0 := by
  obtain ⟨e,v,rfl⟩ := m
  let w : e.idx n → ℂ := (↑) ∘ v
  have r : IsRationalPoint ℚ w := isRationalPoint_vecMap v
  have eq (y) := @MHS.isHodge_iff_action _ _ _ ((M y).eval e) w
  simp only [MHS.IsHodge, r, true_and, MHS.eval_action] at eq
  by_cases w₀ : w ∈ ((M x).eval e).W 0
  · obtain ⟨f,a,hf⟩ := (h e).2 w
    refine ⟨e.idx n, inferInstance, f, a, ?_⟩
    filter_upwards [(h e).1,hf] with y he hy
    refine (eq y).symm.trans ?_
    rw [he, hy, and_iff_right w₀]
  · refine ⟨Unit, inferInstance, fun _ _ => 1, analyticAt_const, ?_⟩
    filter_upwards [(h e).1] with y he
    refine (eq y).symm.trans ?_
    rw [he]
    exact iff_of_false (fun h => w₀ h.1) (fun z => one_ne_zero (α := ℂ) (congrFun z ()))

structure Local (X : (B → ℂ) → RSys ⊤ HT n) (x : B → ℂ) : Prop where
  mixed (y) : (X y).IsMHS id
  frame : AnalyticAt ℂ (fun y => (X y).P.val) x
  weight : ∀ᶠ y in 𝓝 x, (X y).W id = (X x).W id
  fixed : ∀ᶠ y in 𝓝 x, (X y).FdR id = (X x).FdR id

variable {M : (B → ℂ) → MHS n} {X : (B → ℂ) → RSys ⊤ HT n}

lemma Local.foam (h : Local X x) (m : ∀ y, (X y).HasMHS id (M y)) :
    Foam M x := by
  refine ⟨h.weight.mono (fun y hy => by rw [← (m y).W_eq, ← (m x).W_eq, hy]),
    fun v => ?_⟩
  let s := (X x).FdR id 0
  obtain ⟨q,c⟩ := s.exists_isCompl
  let e := (s.projection q c).toContinuousLinearMap
  have a := h.frame.matrix_mulVec (analyticAt_const (v := v))
  refine ⟨_, ((e.analyticAt _).comp a).sub a, ?_⟩
  filter_upwards [h.fixed] with y f
  rw [← (m y).F_eq, ← (X y).P_mem_dRSub, ← RSys.FdR, f,
    Pi.sub_apply, Function.comp_apply, sub_eq_zero]
  exact (Submodule.projection_eq_self_iff c _).symm

omit [Fintype B] in
lemma comparison (g : (B → ℂ) → GL n ℂ) (M : (B → ℂ) → MHS n)
    (y) : (⟨(g y)⁻¹,(M y).action⟩ : RSys ⊤ HT n).HasMHS id (M y) :=
  ⟨fun _ => rfl, fun _ => definedOver_top _⟩

lemma of_filtered (h : FilteredAt M x) :
    ∃ X, Local X x ∧ ∀ y, (X y).HasMHS id (M y) := by
  obtain ⟨w,g,a,f⟩ := h
  refine ⟨_,⟨fun y => (comparison g M y).isMHS, ?_, ?_, ?_⟩, comparison g M⟩
  · simp only [coe_units_inv]
    exact (analyticAt_matrix_iff.mpr a).matrix_inv (g x).isUnit
  · simpa only [(comparison g M _).W_eq] using w
  · filter_upwards [f] with y hy
    funext i
    ext v
    rw [RSys.mem_FdR_iff, RSys.mem_FdR_iff, (comparison g M y).F_eq,
      (comparison g M x).F_eq]
    simp only [inv_inv]
    rw [hy, f.self_of_nhds]

-- adapt W_eval
private lemma FdR_eval {X Y : RSys ⊤ HT n} (hx : X.IsMHS id) (hy : Y.IsMHS id)
    (h : X.FdR id = Y.FdR id) (e : TensorExpr) :
    (X.eval e).FdR id = (Y.eval e).FdR id := by
  induction e with
  | x => exact h
  | one => rfl
  | plus _ _ ih jh =>
    funext k
    rw [RSys.eval_plus, RSys.eval_plus, RSys.sum_FdR, RSys.sum_FdR, ih, jh]
  | tens _ _ ih jh =>
    funext k
    rw [RSys.eval_tens, RSys.eval_tens,
      (hx.eval _).exhausts.tens_FdR (hx.eval _).exhausts,
      (hy.eval _).exhausts.tens_FdR (hy.eval _).exhausts, ih, jh]
  | dual _ ih =>
    funext k
    rw [RSys.eval_dual, RSys.eval_dual,
      (hx.eval _).exhausts.dual_FdR,
      (hy.eval _).exhausts.dual_FdR, ih]

lemma Local.eval (h : Local X x) (e : TensorExpr) :
    Local (fun y => (X y).eval e) x where
  mixed y := (h.mixed _).eval _
  weight := h.weight.mono fun _ w => OAI.NumberTheory.Transcendence.IteratedPeriods.UniformTensors.weightFiltration_eval_eq (h.mixed _) (h.mixed _) w e
  fixed := h.fixed.mono fun _ f => FdR_eval (h.mixed _) (h.mixed _) f e
  frame := by
    induction e with
    | x => exact h.frame
    | one => exact analyticAt_const
    | plus _ _ u v => exact u.fromBlocks analyticAt_const analyticAt_const v
    | tens _ _ u v => exact OAI.Analysis.AnalyticAt.matrix_kronecker u v
    | dual _ u =>
      simp only [RSys.eval_dual, RSys.dual_P, glDual_val, coe_units_inv]
      exact (u.matrix_inv (Units.isUnit _)).matrix_transpose

lemma Local.augment (h : Local X x) (t : RSys ⊤ HT Unit) (m : t.IsMHS id) :
    Local (fun y => (X y).sum t) x where
  mixed y := (h.mixed _).sum m
  frame := h.frame.fromBlocks analyticAt_const analyticAt_const
    (analyticAt_const (v := t.P.val))
  weight := by
    filter_upwards [h.weight] with y w
    funext i
    rw [RSys.sum_W, RSys.sum_W, w]
  fixed := by
    filter_upwards [h.fixed] with y f
    funext i
    rw [RSys.sum_FdR, RSys.sum_FdR, f]

lemma analytic (h : FilteredAt M x) : CutsAt M x := by
  obtain ⟨X,h,m⟩ := of_filtered h
  rintro S (s|s)
  · exact foam_cut (fun e => (h.eval e).foam fun y => (m y).eval e) s
  · have t := comparison (fun _ => 1) (fun _ => MHS.step Unit (-1)) x
    exact foam_cut (M := aug ∘ M)
      (fun e => ((h.augment _ t.isMHS).eval e).foam fun y => ((m y).sum t).eval e) s

end Swell

public theorem GenericGroup.of_prerequisites [Sounding] : GenericGroup where
  analytic := Swell.analytic
  of_cuts := Swell.breezy

end OAI.NumberTheory.Transcendence.GeometricPeriods
