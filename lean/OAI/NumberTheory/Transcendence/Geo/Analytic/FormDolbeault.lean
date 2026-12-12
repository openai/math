module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormTwist
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtDolbeault

/-! # Dolbeault differentials

On a complex manifold, the exterior algebra carries two anticommuting
differentials, the pieces of d in bidegrees (1,0) and (0,1). We obtain
them by splitting d according to parity for an involution (sign change
in holomorphic degree). The coordinate formulas identify them as
the usual Dolbeault operators and give their exact bidegrees.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff
open Wirtinger
open Complex (I)
open scoped ComplexConjugate QuickTower

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
  {U U' : Opens X} {V : Opens Y}

-- Conjugate d by the involution.
private def diff : Form X U →ₗ[ℂ] Form X U :=
  let H := (twist (-1) 1).toLinearMap
  H.comp (d.comp H)

/-- The part of d raising holomorphic degree. -/
def del : Form X U →ₗ[ℂ] Form X U := (2:ℂ)⁻¹ • (d - diff)

/-- The part of d raising antiholomorphic degree. -/
def dbar : Form X U →ₗ[ℂ] Form X U := (2:ℂ)⁻¹ • (d + diff)

variable (α β : Form X U) {P : E → X} {t : E}

theorem del_def : del α = (2:ℂ)⁻¹ • (d α - twist (-1) 1 (d (twist (-1) 1 α))) := by rfl
theorem dbar_def : dbar α = (2:ℂ)⁻¹ • (d α + twist (-1) 1 (d (twist (-1) 1 α))) := by rfl

theorem del_add_dbar : del α + dbar α = d α := by rw [del_def, dbar_def]; module

theorem eventually_eval_twist (a b : ℂ) (hp : HolAt P t) :
    (twist a b α).eval P =ᶠ[𝓝 t] (fun s => Ext.twist a b (α.eval P s)) :=
  hp.eventually.mono fun _ h => eval_twist a b α h

theorem eventually_eval_hproj (p : ℤ) (hp : HolAt P t) :
    (hproj p α).eval P =ᶠ[𝓝 t] (fun s => Ext.hproj p (α.eval P s)) :=
  hp.eventually.mono fun _ h => eval_hproj p α h

theorem eval_del (hp : HolAt P t) (ht : Tests U P t) :
    (del α).eval P t = Ext.del (α.eval P) t := by
  rw [del_def, eval_smul, eval_sub, eval_twist _ _ _ hp, eval_d _ ht, eval_d _ ht,
    Ext.d_congr (eventually_eval_twist α (-1) 1 hp),
    Ext.twist_d_twist (α.differentiableAt_eval ht), ← Ext.del_add_dbar]
  generalize Ext.del _ t = x, Ext.dbar _ t = y
  module

theorem eval_dbar (hp : HolAt P t) (ht : Tests U P t) :
    (dbar α).eval P t = Ext.dbar (α.eval P) t := by
  apply add_left_cancel (a := (del α).eval P t)
  rw [← eval_add, del_add_dbar, eval_d α ht, eval_del α hp ht, Ext.del_add_dbar]

theorem eventually_eval_del (hp : HolAt P t) (ht : Tests U P t) :
    (del α).eval P =ᶠ[𝓝 t] Ext.del (α.eval P) :=
  (hp.eventually.and ht.eventually).mono fun _ h => eval_del α h.1 h.2

theorem twist_del (a b : ℂ) (α : Form X U) :
    twist a b (del α) = a • del (twist a b α) :=
  ext_hol' fun hp ht => by
    rw [eval_twist _ _ _ hp, eval_smul, eval_del _ hp ht, eval_del _ hp ht,
      Ext.del_congr (eventually_eval_twist _ _ _ hp)]
    exact Ext.twist_del _ _ (α.differentiableAt_eval ht)

theorem hproj_del (p : ℤ) (α : Form X U) :
    hproj p (del α) = del (hproj (p-1) α) :=
  ext_hol' fun hp ht => by
    rw [eval_hproj _ _ hp, eval_del _ hp ht, eval_del _ hp ht,
      Ext.del_congr (eventually_eval_hproj _ _ hp)]
    exact Ext.hproj_del _ (α.differentiableAt_eval ht)

theorem eventually_eval_dbar (hp : HolAt P t) (ht : Tests U P t) :
    (dbar α).eval P =ᶠ[𝓝 t] Ext.dbar (α.eval P) :=
  (hp.eventually.and ht.eventually).mono fun _ h => eval_dbar α h.1 h.2

theorem twist_dbar (a b : ℂ) (α : Form X U) :
    twist a b (dbar α) = b • dbar (twist a b α) :=
  ext_hol' fun hp ht => by
    rw [eval_twist _ _ _ hp, eval_smul, eval_dbar _ hp ht, eval_dbar _ hp ht,
      Ext.dbar_congr (eventually_eval_twist _ _ _ hp)]
    exact Ext.twist_dbar _ _ (α.differentiableAt_eval ht)

theorem hproj_dbar (p : ℤ) (α : Form X U) :
    hproj p (dbar α) = dbar (hproj p α) :=
  ext_hol' fun hp ht => by
    rw [eval_hproj _ _ hp, eval_dbar _ hp ht, eval_dbar _ hp ht,
      Ext.dbar_congr (eventually_eval_hproj _ _ hp)]
    exact Ext.hproj_dbar _ (α.differentiableAt_eval ht)

theorem proj_del (n : ℤ) (α : Form X U) :
    proj n (del α) = del (proj (n-1) α) := by
  simp [del_def, proj_d, proj_twist]

theorem biproj_del (p q : ℤ) (α : Form X U) :
    biproj p q (del α) = del (biproj (p-1) q α) := by
  rw [biproj_apply, biproj_apply, proj_del, hproj_del, show p+q-1 = (p-1)+q by omega]

theorem del_sign :
    del (sign α) = -sign (del α) := by
  simpa [twist_diag, sign] using congrArg Neg.neg (twist_del (-1) (-1) α).symm

@[simp] theorem del_one : del (1 : Form X U) = 0 := by simp [del_def]

theorem del_mul :
    del (α * β) = del α * β + sign α * del β := by
  simp [del_def, d_mul, ← sign_twist, sub_mul, mul_sub]
  rw [add_sub_add_comm, smul_add]

theorem proj_dbar (n : ℤ) (α : Form X U) :
    proj n (dbar α) = dbar (proj (n-1) α) := by
  simp [dbar_def, proj_d, proj_twist]

theorem biproj_dbar (p q : ℤ) (α : Form X U) :
    biproj p q (dbar α) = dbar (biproj p (q-1) α) := by
  rw [biproj_apply, biproj_apply, proj_dbar, hproj_dbar, show p+q-1 = p+(q-1) by omega]

theorem dbar_sign :
    dbar (sign α) = -sign (dbar α) := by
  simpa [twist_diag, sign] using congrArg Neg.neg (twist_dbar (-1) (-1) α).symm

@[simp] theorem dbar_one : dbar (1 : Form X U) = 0 := by simp [dbar_def]

theorem dbar_mul :
    dbar (α * β) = dbar α * β + sign α * dbar β := by
  simp [dbar_def, d_mul, ← sign_twist, add_mul, mul_add]
  rw [add_add_add_comm]

variable {α} {n p q : ℤ}

theorem HasDeg.del (h : HasDeg α n) : HasDeg (del α) (n+1) := by
  rw [← proj_eq_self_iff, proj_del, add_sub_cancel_right, h.proj_self]

theorem HasHDeg.del (h : HasHDeg α p) : HasHDeg (del α) (p+1) := by
  rw [← hproj_eq_self_iff, hproj_del, add_sub_cancel_right, h.hproj_self]

theorem HasType.del (h : HasType α p q) : HasType (del α) (p+1) q := by
  rw [← biproj_eq_self_iff, biproj_del, add_sub_cancel_right, h.biproj_self]

theorem del_pull {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : HolOn f U) (b : Form Y V) :
    del (pull f hf mf b) = pull f hf mf (del b) := by
  simp [del_def, d_pull, twist_pull h]

theorem del_restr (le : U ≤ U') (b : Form X U') :
    del (restr le b) = restr le (del b) :=
  del_pull regOn_id b

theorem HasDeg.dbar (h : HasDeg α n) : HasDeg (dbar α) (n+1) := by
  rw [← proj_eq_self_iff, proj_dbar, add_sub_cancel_right, h.proj_self]

theorem HasHDeg.dbar (h : HasHDeg α p) : HasHDeg (dbar α) p := by
  rw [← hproj_eq_self_iff, hproj_dbar, h.hproj_self]

theorem HasType.dbar (h : HasType α p q) : HasType (dbar α) p (q+1) := by
  rw [← biproj_eq_self_iff, biproj_dbar, add_sub_cancel_right, h.biproj_self]

theorem dbar_pull {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : HolOn f U) (b : Form Y V) :
    dbar (pull f hf mf b) = pull f hf mf (dbar b) := by
  simp [dbar_def, d_pull, twist_pull h]

theorem dbar_restr (le : U ≤ U') (b : Form X U') :
    dbar (restr le b) = restr le (dbar b) :=
  dbar_pull regOn_id b

private theorem sum4 (α : Form X U) :
    del (del α) + (del (dbar α) + dbar (del α)) + dbar (dbar α) = 0 := by
  rw [← add_assoc, add_assoc _ (dbar (del α)), ← map_add, ← map_add, del_add_dbar, del_add_dbar, d_d]

private theorem square_hdeg (h : HasHDeg α p) : del (del α) = 0 ∧ dbar (dbar α) = 0 := by
  have h₁ := h.del.del
  have h₂ := h.dbar.del.add h.del.dbar
  have h₃ := h.dbar.dbar
  have H (k : ℤ) := congrArg (hproj k) (sum4 α)
  simp only [map_add, map_zero] at H
  -- group middle term for projection
  constructor
  · specialize H (p+1+1)
    rw [h₁.hproj_self, ← map_add (hproj _) (del (dbar α)), h₂.hproj_eq,
      ite_eq_right (by omega), h₃.hproj_eq, ite_eq_right (by omega)] at H
    simpa using H
  · specialize H p
    rw [h₁.hproj_eq, ite_eq_right (by omega), ← map_add (hproj _) (del (dbar α)), h₂.hproj_eq,
      ite_eq_right (by omega), h₃.hproj_self] at H
    simpa using H

variable (α)

@[simp] theorem del_del : del (del α) = 0 := by
  refine ext_hproj fun p => ?_
  rw [map_zero, hproj_del, hproj_del]
  exact (square_hdeg (hasHDeg_hproj ..)).1

@[simp] theorem dbar_dbar : dbar (dbar α) = 0 := by
  refine ext_hproj fun p => ?_
  rw [map_zero, hproj_dbar, hproj_dbar]
  exact (square_hdeg (hasHDeg_hproj ..)).2

theorem del_dbar : del (dbar α) = -dbar (del α) :=
  eq_neg_of_add_eq_zero_left (by simpa using sum4 α)

theorem dbar_del : dbar (del α) = -del (dbar α) := by rw [del_dbar, neg_neg]

theorem d_del : d (del α) = -del (d α) := by simp only [← del_add_dbar, map_add, del_del,
  zero_add, dbar_del]

theorem d_dbar : d (dbar α) = -dbar (d α) := by simp only [← del_add_dbar, map_add, dbar_dbar,
  add_zero, del_dbar]

theorem twist_d (a b : ℂ) (α : Form X U) :
    twist a b (d α) = a • del (twist a b α) + b • dbar (twist a b α) := by
  rw [← del_add_dbar, map_add, twist_del, twist_dbar]

theorem del_bar : del (bar α) = bar (dbar α) := by
  rw [del_def, dbar_def]
  simp only [bar_smul, map_inv₀, map_ofNat, map_add, bar_twist, map_neg, map_one, ← d_bar]
  simp [twist_d, sub_eq_add_neg, add_comm]

theorem dbar_bar : dbar (bar α) = bar (del α) := by
  rw [← bar_bar (dbar (bar α)), ← del_bar, bar_bar]

variable {α}

theorem HasHDeg.del_eq (h : HasHDeg α p) :
    Form.del α = hproj (p+1) (d α) := by
  rw [← del_add_dbar, map_add, h.del.hproj_self, h.dbar.hproj_eq, ite_eq_right (by omega), add_zero]

theorem HasHDeg.dbar_eq (h : HasHDeg α p) :
    Form.dbar α = hproj p (d α) := by
  rw [← del_add_dbar, map_add, h.dbar.hproj_self, h.del.hproj_eq, ite_eq_right (by omega), zero_add]

theorem HasHDeg.d_eq_zero (h : HasHDeg α p) :
    d α = 0 ↔ Form.del α = 0 ∧ Form.dbar α = 0 :=
  ⟨fun e => by simp [h.del_eq, h.dbar_eq, e], fun hh => by rw [← del_add_dbar, hh.1, hh.2, zero_add]⟩

variable {f : X → ℂ}

theorem hasType_ofFun (hf : SmoothOn f U) : HasType (ofFun f hf) 0 0 :=
  (hasDeg_ofFun hf).type_zero

theorem eval_del_ofFun {hf : SmoothOn f U} (hp : HolAt P t) (ht : Tests U P t) :
    (del (ofFun f hf)).eval P t = Ext.ι (plus (fderiv ℝ (f ∘ P) t)) := by
  rw [eval_del _ hp ht, ← Ext.del_algebraMap (((hf ht.mem).comp ht.smoothAt).differentiableAt)]
  exact Ext.del_congr (ht.eventually.mono fun _ h => eval_ofFun h)

theorem eval_dbar_ofFun {hf : SmoothOn f U} (hp : HolAt P t) (ht : Tests U P t) :
    (dbar (ofFun f hf)).eval P t = Ext.ι (minus (fderiv ℝ (f ∘ P) t)) := by
  rw [eval_dbar _ hp ht, ← Ext.dbar_algebraMap (((hf ht.mem).comp ht.smoothAt).differentiableAt)]
  exact Ext.dbar_congr (ht.eventually.mono fun _ h => eval_ofFun h)

theorem dbar_ofFun (h : HolOn f U) : dbar (ofFun f h.smoothOn) = 0 :=
  ext_hol' fun hp ht => by
    rw [eval_dbar_ofFun hp ht, ((h ht.mem).comp hp).isPlus_fderiv.minus_eq, map_zero, eval_zero]

theorem del_ofFun (h : HolOn f U) : del (ofFun f h.smoothOn) = d (ofFun f h.smoothOn) := by
  rw [← del_add_dbar, dbar_ofFun h, add_zero]

theorem hasType_d_ofFun (h : HolOn f U) : HasType (d (ofFun f h.smoothOn)) 1 0 := by
  rw [← del_ofFun h]; exact (hasType_ofFun _).del

theorem hasType_dlog (h : HolOn f U) (hn : ∀ x ∈ U, f x ≠ 0) :
    HasType (dlog f h.smoothOn hn) 1 0 :=
  (hasType_ofFun _).mul (hasType_d_ofFun h)

theorem eqAt_del {β : Form X U'} {x : X} (h : ∀ᶠ x' in 𝓝 x, α.EqAt β x')
    (hx : x ∈ U) (hx' : x ∈ U') : (del α).EqAt (del β) x := by
  apply eqAt_of_hol
  rintro _ _ _ rfl hp
  rw [eval_del _ hp ⟨hp.smoothAt,hx⟩, eval_del _ hp ⟨hp.smoothAt,hx'⟩]
  exact Ext.del_congr (eventuallyEq_eval h hp.continuousAt)

theorem eqAt_dbar {β : Form X U'} {x : X} (h : ∀ᶠ x' in 𝓝 x, α.EqAt β x')
    (hx : x ∈ U) (hx' : x ∈ U') : (dbar α).EqAt (dbar β) x := by
  apply eqAt_of_hol
  rintro _ _ _ rfl hp
  rw [eval_dbar _ hp ⟨hp.smoothAt,hx⟩, eval_dbar _ hp ⟨hp.smoothAt,hx'⟩]
  exact Ext.dbar_congr (eventuallyEq_eval h hp.continuousAt)

section Model
variable [CManifold E] {D : Opens E} {a : E → Ext E}

theorem eval_del_ofModel (ha : SmoothOn a D) (ht : t ∈ D) :
    (del (ofModel a ha)).eval id t = Ext.del a t := by
  rw [eval_del _ holAt_id (Tests.id ht)]
  exact Ext.del_congr ((D.isOpen.eventually_mem ht).mono fun _ => eval_id_ofModel)

@[simp] theorem del_constModel (x : Ext E) : del (constModel D x) = 0 := by
  refine ext_model fun t ht => ?_
  rw [eval_del _ holAt_id (Tests.id ht), eval_zero]
  exact (Ext.del_congr ((D.isOpen.eventually_mem ht).mono fun _ => eval_id_constModel x)).trans
    (Ext.del_const ..)

theorem eval_dbar_ofModel (ha : SmoothOn a D) (ht : t ∈ D) :
    (dbar (ofModel a ha)).eval id t = Ext.dbar a t := by
  rw [eval_dbar _ holAt_id (Tests.id ht)]
  exact Ext.dbar_congr ((D.isOpen.eventually_mem ht).mono fun _ => eval_id_ofModel)

@[simp] theorem dbar_constModel (x : Ext E) : dbar (constModel D x) = 0 := by
  refine ext_model fun t ht => ?_
  rw [eval_dbar _ holAt_id (Tests.id ht), eval_zero]
  exact (Ext.dbar_congr ((D.isOpen.eventually_mem ht).mono fun _ => eval_id_constModel x)).trans
    (Ext.dbar_const ..)

end Model
end Form
end OAI.NumberTheory.Transcendence.Analytic
