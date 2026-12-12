module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSh
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormPoincare

/-! # The smooth de Rham resolution
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

theorem qiso_of_resolution {A : Type*} [AddCommGroup A] {k : ℤ} {X : Cx}
    (f : Cx.single k A ⟶ₖ X) (h : X.IsGE k)
    (inj : Function.Injective (f.f k))
    (ker : ∀ x, X.Cycle x → ∃ a, f.f k a = x)
    (ex : ∀ i, i ≠ k → ∀ x : X.E i, X.Cycle x → X.Bdry x) :
    f.Qiso := by
  intro i
  by_cases e : i = k
  · subst i
    constructor
    · rw [f.H_inj_iff]
      rintro x _ ⟨y,hy⟩
      have := h (k-1) (by omega)
      rw [Subsingleton.elim y 0, map_zero] at hy
      rw [inj (hy.symm.trans (map_zero _).symm)]
      exact Cx.bdry_zero
    · rw [f.H_surj_iff]
      intro x hx
      obtain ⟨a,rfl⟩ := ker x hx
      exact ⟨a, Cx.single.cycle a, by simp⟩
  · have := Cx.single.subsingleton (A:=A) e
    have := Cx.exact_iff.mpr (ex i e)
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {U : Opens X} {x : X}

lemma germ_surj_cycle {i : ℤ} {a : (stalk x).cx.E i} (ha : (stalk x).cx.Cycle a) :
    ∃ (U : Opens X) (hx : x ∈ U) (α : Form X U),
      α.HasDeg i ∧ d α = 0 ∧ germ hx α = a := by
  obtain ⟨U,hx,α,h,e⟩ := germ_surj_deg a.property
  have hc : germ hx (d α) = 0 := by rw [germ_d, e]; exact (CDGA.cycle_iff _).mp ha
  obtain ⟨V,hx',le,hc'⟩ := (germ_eq_zero hx).mp hc
  exact ⟨V,hx',restr le α,h.restr le,by rwa [d_restr],by rwa [germ_restr]⟩

variable (X)

theorem shConst_qiso [CManifold X] : (shConst X).single.Qiso := by
  intro x
  change X at x
  change ((stalk x).singleMap ((shConst X).app x)).Qiso
  refine qiso_of_resolution _ ((stalk x).isGE_zero stalk_nonneg) ?_ ?_ ?_
  · intro a b h
    exact Cx.single.ext ((algebraMap ℂ (stalk x)).injective
      (congrArg (fun z => z.val) h))
  · intro a ha
    obtain ⟨U,hx,α,h,hc,e⟩ := germ_surj_cycle ha
    obtain ⟨V,hv,le,he⟩ := local_poincare_zero h hc hx
    refine ⟨Cx.single.mk 0 (α.value x), CDGA.e_ext ?_⟩
    change algebraMap ℂ _ (α.value x) = _
    rw [← e, ← germ_restr le hv, he, AlgHom.commutes]
  · intro i hi a ha
    obtain ⟨U,hx,α,h,hc,e⟩ := germ_surj_cycle ha
    obtain ⟨V,hv,le,β,hβ,he⟩ := local_poincare h hc hi hx
    exact (CDGA.bdry_iff _).mpr
      ⟨germ hv β, hβ.germ hv, by rw [← germ_d, he, germ_restr, e]⟩

end Form

open Form

theorem SmoothContractible.qiso {X : Type*} [TopologicalSpace X] [Plots X]
    {U : Opens X} {x : X} (h : SmoothContractible U x) :
    (constCx X U).Qiso := by
  refine qiso_of_resolution _ cx_isGE ?_ ?_ ?_
  · intro a b e
    have : Nonempty U := ⟨⟨x,h.1⟩⟩
    exact Cx.single.ext ((algebraMap ℂ (Form X U)).injective (congrArg val e))
  · intro a ha
    exact ⟨Cx.single.mk 0 ((val a).value x),
      val_injective (h.poincare_zero (hasDeg_val a) ((cycle_iff _).mp ha)).symm⟩
  · exact fun _ hi a ha =>
      (bdry_iff _).mpr (h.poincare (hasDeg_val a) ((cycle_iff _).mp ha) hi)

end OAI.NumberTheory.Transcendence.Analytic
