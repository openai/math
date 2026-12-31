module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Restriction and duality for finite-dimensional semisimple actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.RAct

open Set
variable {G H : Type} [Group G] [Group H]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {a : RAct G E} {u v : Submodule ℂ E}

lemma Stable.sup (hu : a.Stable u) (hv : a.Stable v) : a.Stable (u ⊔ v) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_, hu g y hy, _, hv g z hz, (map_add _ _ _).symm⟩

lemma Stable.inf (hu : a.Stable u) (hv : a.Stable v) : a.Stable (u ⊓ v) :=
  fun g x hx => ⟨hu g x hx.1,hv g x hx.2⟩

private structure Large (a : RAct G E) (u : Submodule ℂ E) : Prop where
  stable : a.Stable u
  hits (v : Submodule ℂ E) : a.Stable v → Disjoint u v → v ≤ ⊥

private lemma Large.inf (hu : Large a u) (hv : Large a v) : Large a (u ⊓ v) where
  stable := hu.stable.inf hv.stable
  hits w hw d := hv.hits w hw (disjoint_iff_inf_le.mpr
    (hu.hits _ (hv.stable.inf hw) (by simpa only [disjoint_iff_inf_le, ← inf_assoc] using d)))

private lemma enlarge [FiniteDimensional ℂ E] (hu : a.Stable u) :
    ∃ v, a.Stable v ∧ Disjoint u v ∧ Large a (u ⊔ v) := by
  let s := { v | a.Stable v ∧ Disjoint u v }
  let v := wellFounded_gt.min s ⟨⊥,fun g x hx => by
    rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _,disjoint_bot_right⟩
  obtain ⟨hv,d⟩ : v ∈ s := wellFounded_gt.min_mem _ _
  refine ⟨v,hv,d,hu.sup hv,fun w hw k => ?_⟩
  have dis : Disjoint u (v ⊔ w) := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx'
    have ez := Submodule.disjoint_def.mp k z
      (Submodule.mem_sup.mpr ⟨_,hx,_,v.neg_mem hy,by abel⟩) hz
    subst z
    simpa only [add_zero] using Submodule.disjoint_def.mp d _ hx (by simpa)
  have : ¬ v < v ⊔ w := wellFounded_gt.not_lt_min s ⟨hv.sup hw,dis⟩
  exact k (le_trans (show w ≤ v from by simpa [lt_iff_le_not_ge] using this) le_sup_right)
    le_rfl

variable {N : Subgroup G} [N.Normal]

private lemma stable_res_shift (hu : (a.res N.subtype).Stable u) (g) :
    (a.res N.subtype).Stable (u.comap (a g).toLinearMap) := by
  intro k x hx
  change a g (a (k:G) x) ∈ u
  rw [← a.step,show (k:G)*g = g*(g⁻¹*k*g) by group,a.step]
  exact hu ⟨_,(inferInstance : N.Normal).conj_mem' _ k.prop g⟩ _ hx

lemma back (a : RAct G E) (g x) : a g⁻¹ (a g x) = x := by
  rw [← a.step,mul_inv_cancel,a.start]

private lemma Large.shift (hu : Large (a.res N.subtype) u) (g) :
    Large (a.res N.subtype) (u.comap (a g).toLinearMap) where
  stable := stable_res_shift hu.stable g
  hits v hv d := by
    intro x hx
    have hx' : a g x = 0 := hu.hits _ (stable_res_shift hv g⁻¹)
      (Submodule.disjoint_def.mpr fun y hy hy' => by
        have e : a g (a g⁻¹ y) = y := by rw [← a.step,inv_mul_cancel,a.start]
        rw [← e,Submodule.disjoint_def.mp d (a g⁻¹ y) (show a g _ ∈ u by rwa [e]) hy',map_zero])
      (show a g⁻¹ (a g x) ∈ v by rwa [a.back])
    rw [← a.back g x,hx',map_zero]
    exact Submodule.zero_mem _

/-- Restriction to a normal subgroup preserves semisimplicity.
The smallest essential stable subspace for the restricted action
is stable for the whole action, and hence must be everything. -/
lemma Semisimple.res [FiniteDimensional ℂ E] (h : a.Semisimple) :
    (a.res N.subtype).Semisimple := by
  intro u hu
  obtain ⟨v,hv,d,k⟩ := enlarge hu
  classical
  let s := { w | Large (a.res N.subtype) w }
  let f (w : Submodule ℂ E) := Module.finrank ℂ w
  let wf := (measure f).wf
  let w := wf.min s ⟨_,k⟩
  have hw : Large (a.res N.subtype) w := wf.min_mem _ _
  have least {z} (hz : Large (a.res N.subtype) z) : w ≤ z := by
    by_contra e
    exact wf.not_lt_min s (hw.inf hz)
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left
        (fun l => e (le_trans l inf_le_right))))
  obtain ⟨z,hz,c⟩ := h w fun g _ hx => least (hw.shift g) hx
  have ez : z = ⊥ := le_bot_iff.mp (hw.hits z (fun g => hz _) c.disjoint)
  have ew : w = ⊤ := by simpa [ez] using c.sup_eq_top
  exact ⟨v,hv,d,codisjoint_iff_le_sup.mpr (ew ▸ least k)⟩

lemma Semisimple.twist (h : a.Semisimple) (χ) : (a.twist χ).Semisimple := by
  intro u hu
  have hu' : a.Stable u := fun g x hx => by
    simpa [twist_run,smul_smul,(χ g).ne_zero] using
      u.smul_mem (χ g : ℂ)⁻¹ (hu g x hx)
  obtain ⟨v,hv,c⟩ := h u hu'
  exact ⟨v,fun g x hx => v.smul_mem _ (hv g x hx),c⟩

def dual (a : RAct G E) : RAct G (E →L[ℂ] ℂ) where
  run g := (ContinuousLinearMap.compL ℂ E E ℂ).flip (a g⁻¹)
  start f := by ext; simp [a.start]
  step g k f := by ext; simp [a.step]

lemma dual_run (g f x) : a.dual g f x = f (a g⁻¹ x) := rfl

lemma Semisimple.dual [FiniteDimensional ℂ E] (h : a.Semisimple) :
    a.dual.Semisimple := by
  intro u hu
  let e : Module.Dual ℂ E ≃ₗ[ℂ] (E →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap
  let p := Submodule.orderIsoMapComap e
  let m := p.symm u
  have hm : a.Stable m.dualCoannihilator := by
    intro g x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro f hf
    have hf' : e f ∈ u := hf
    have hl : (a.dual g⁻¹ (e f)).toLinearMap ∈ m := hu g⁻¹ _ hf'
    have k := hx _ hl
    change e f (a g⁻¹⁻¹ x) = 0 at k
    rw [inv_inv] at k
    exact k
  obtain ⟨v,hv,c⟩ := h _ hm
  refine ⟨p v.dualAnnihilator, ?_,?_⟩
  · rintro g _ ⟨f,hf,rfl⟩
    refine ⟨(a.dual g (e f)).toLinearMap,?_,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
      (Submodule.mem_dualAnnihilator f).mp hf _ (hv g⁻¹ x hx)
  · have d := Subspace.isCompl_dualAnnihilator c
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at d
    simpa [m] using d.map p

lemma cover_ker [Finite H] (f : G →* H) : Cover f.ker.subtype := by
  have h (i : f.range) : ∃ g, f g = i := i.prop
  choose r hr using h
  refine ⟨range r, finite_range _, fun g => ⟨_, mem_range_self (f.rangeRestrict g),
    ⟨g * (r (f.rangeRestrict g))⁻¹,?_⟩,?_⟩⟩
  · change f _ = 1
    rw [map_mul,map_inv,hr]
    exact mul_inv_cancel (f g)
  · exact (inv_mul_cancel_right g _).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
