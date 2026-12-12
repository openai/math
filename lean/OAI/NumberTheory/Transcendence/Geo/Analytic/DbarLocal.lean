module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.DbarPDE
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil

/-! # Local Dolbeault lemma

Also the associated elementary descending-filtration argument:
inside the Hodge filtration a smooth form with holomorphic differential
can be replaced locally by a holomorphic form modulo boundaries.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
  {U V : Opens X} {α : Form X U} {x : X} {n p q : ℤ}

lemma HasType.smoothType_chart (h : α.HasType p q) (e : Chart X E) :
    Ext.SmoothTypeOn (e.imageOpen U) p q (α.eval e.symm) :=
  ⟨fun _ hy => (α.smoothOn_chart e hy).contDiffAt, fun _ hy => h.eval (e.symm_regAt hy.1)⟩

lemma dbar_eval_chart (h : dbar α = 0) (e : Chart X E) :
    ∀ y ∈ e.imageOpen U, Ext.dbar (α.eval e.symm) y = 0 := by
  intro y hy
  rw [← eval_dbar _ (e.symm_regAt hy.1) (e.tests_imageOpen hy), h, eval_zero]

lemma solve_of_chart [CManifold E] (e : Chart X E) (hle : V ≤ U)
    (hv : (V : Set X) ⊆ e.source) {g : E → Ext E}
    (hg : Ext.SmoothTypeOn (e.imageOpen V) p q g)
    (he : EqOn (Ext.dbar g) (α.eval e.symm) (e.imageOpen V)) :
    ∃ β : Form X V, β.HasType p q ∧ dbar β = restr hle α := by
  let β := ofSingle e hv g (hg.smoothOn (e.imageOpen V).isOpen)
  refine ⟨β, ?_, ext_of_eqAt (fun x hx => (eqAt_chart e (hv hx)).mpr ?_)⟩
  · exact (hg.hasType_ofModel (e.imageOpen V).isOpen).pull (e.regOn.mono hv)
      (fun _ hx => e.mapsTo_imageOpen (hv hx) hx)
  · have hy := e.mapsTo_imageOpen (hv hx) hx
    have hβ : β.eval e.symm =ᶠ[𝓝 (e x)] g :=
      ((e.imageOpen V).isOpen.eventually_mem hy).mono (fun _ hy => eval_ofSingle e hy)
    rw [eval_dbar _ (e.symm_regAt hy.1) (e.tests_imageOpen hy), Ext.dbar_congr hβ,
      eval_restr (e.tests_imageOpen hy), he hy]

theorem local_dbar (h : α.HasType p q) (hd : dbar α = 0)
    (hq : 0 < q) (hx : x ∈ U) :
    ∃ (V : Opens X) (hle : V ≤ U), x ∈ V ∧
      ∃ β : Form X V, β.HasType p (q-1) ∧ dbar β = restr hle α := by
  obtain ⟨_,e,he⟩ := CManifold.exists_dim x
  obtain ⟨w,ow,hw,-,g,hg,eq⟩ :=
    (h.smoothType_chart e).solve_local (dbar_eval_chart hd e) hq
      ((e.imageOpen U).isOpen.mem_nhds (e.mapsTo_imageOpen he hx))
  let V := U ⊓ e.symm.imageOpen ⟨w,ow⟩
  have sub : (e.imageOpen V : Set _) ⊆ w := by
    intro y hy
    have : e (e.symm y) ∈ w := hy.2.2.2
    rwa [e.right_inv hy.1] at this
  exact ⟨V, inf_le_left, ⟨hx,he,hw⟩,
    solve_of_chart e _ (fun _ hy => hy.2.1) (hg.mono sub) (eq.mono sub)⟩


/-- Removing a holomorphic-degree piece by a coboundary. -/
lemma raise_fil (hf : α.IsFil p) {β : Form X U} (hb : β.HasType p q)
    (he : dbar β = hproj p α) :
    (α - d β).IsFil (p+1) := by
  rw [isFil_add_one]
  refine ⟨hf.sub hb.isFil.d, ?_⟩
  rw [map_sub, hb.isFil.hproj_d, hb.hdeg.hproj_self, he, sub_self]

/-- Local coboundary reduction to top filtration. -/
theorem local_raise_fil (hf : α.IsFil p) (hn : α.HasDeg n)
    (hd : (d α).IsFil (n+1)) (hx : x ∈ U) :
    ∃ (V : Opens X) (hle : V ≤ U), x ∈ V ∧
      ∃ β : Form X V, β.IsFil p ∧ β.HasDeg (n-1) ∧ (restr hle α - d β).IsFil n := by
  induction p using Int.inductionOn' (b:=n) generalizing U α with
  | zero =>
    exact ⟨U, le_rfl, hx, 0, isFil_zero _, hasDeg_zero _, by rw [map_zero, sub_zero]; exact hf.restr _⟩
  | succ p hp _ =>
    exact ⟨U, le_rfl, hx, 0, isFil_zero _, hasDeg_zero _, by
      rw [map_zero, sub_zero]; exact (hf.restr _).mono (by omega)⟩
  | pred p hp ih =>
    -- Here α is in step p-1.
    have hbar : dbar (hproj (p-1) α) = 0 := by
      rw [← hf.hproj_d]
      exact hd.hproj_eq_zero (by omega)
    obtain ⟨V,le,hv,β,hb,he⟩ := local_dbar (hn.type_hproj _) hbar (by omega) hx
    rw [← hproj_restr] at he
    have hnew := raise_fil (hf.restr le) hb he
    rw [sub_add_cancel] at hnew
    have hb' : β.HasDeg (n-1) := by convert hb.deg using 1; omega
    obtain ⟨W,le',hw,γ,hg,hg',he'⟩ := ih hnew
      ((hn.restr le).sub (by simpa using hb'.d))
      (by rw [map_sub, d_d, sub_zero, d_restr]; exact hd.restr _) hv
    refine ⟨W, le_trans le' le, hw, restr le' β + γ,
      (hb.isFil.restr le').add (hg.mono (by omega)), (hb'.restr le').add hg', ?_⟩
    rw [map_add, sub_add_eq_sub_sub, d_restr, ← restr_restr le' le, ← map_sub]
    exact he'

lemma top_fil_dbar (hf : α.IsFil n) (hn : α.HasDeg n)
    (hd : (d α).IsFil (n+1)) : α.HasType n 0 ∧ dbar α = 0 := by
  have ht := hn.type_of_isFil hf
  exact ⟨ht, (ht.hdeg.dbar_eq).trans (hd.hproj_eq_zero (by omega))⟩

end Form
end OAI.NumberTheory.Transcendence.Analytic
