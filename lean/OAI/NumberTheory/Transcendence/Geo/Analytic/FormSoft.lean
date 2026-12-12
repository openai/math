module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSh
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic

/-! # Softness of smooth forms

On a Hausdorff paracompact space with bump functions, sheaves of
modules over smooth functions are soft.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {U V : Opens X} {x : X}

lemma germ_ofFun_eq {f g : X → ℂ} {hf : SmoothOn f U} {hg : SmoothOn g V}
    {hx : x ∈ U} {hx' : x ∈ V} :
    germ hx (ofFun f hf) = germ hx' (ofFun g hg) ↔ f =ᶠ[𝓝 x] g := by
  rw [germ_eq]
  apply eventually_congr
  filter_upwards [U.isOpen.eventually_mem hx, V.isOpen.eventually_mem hx'] with y hy hy'
  rw [(hasDeg_ofFun hf).eqAt_iff (hasDeg_ofFun hg), value_ofFun hy, value_ofFun hy']

lemma germ_ofFun_const {f : X → ℂ} {hf : SmoothOn f U} (hx : x ∈ U) {c : ℂ}
    (e : f =ᶠ[𝓝 x] fun _ => c) :
    germ hx (ofFun f hf) = algebraMap ℂ _ c := by
  rw [← (germ hx).commutes, ← ofFun_const]
  exact germ_ofFun_eq.mpr e

variable [ParacompactSpace X] [T2Space X] [HasBump X]

lemma exists_deg0_bump {K L : Set X} (hk : IsClosed K) (hl : IsClosed L)
    (h : Disjoint K L) :
    ∃ s, (sh X).deg0.sheets.Global s ∧ (∀ x ∈ K, s x = 1) ∧ ∀ x ∈ L, s x = 0 := by
  obtain ⟨f,hf,sub,-,eq⟩ := exists_bump_closed hk
    (hl.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp h))
  have hg : SmoothOn (fun x => (f x : ℂ)) (⊤ : Opens X) := fun x _ => (hf x).ofReal
  let hx (x : X) : x ∈ (⊤ : Opens X) := trivial
  refine ⟨fun x => ⟨_, (hasDeg_ofFun hg).germ (hx x)⟩, global_germHom (ofFun _ hg), ?_, ?_⟩
  · intro x hx'
    refine GA.Piece.ext ((germ_ofFun_const (hx x) ?_).trans (map_one _))
    filter_upwards [eventually_nhdsSet_iff_forall.mp eq x hx'] with y hy
    simp [hy]
  · intro x hx'
    refine GA.Piece.ext ((germ_ofFun_const (hx x) ?_).trans (map_zero _))
    have h0 : x ∉ tsupport f := fun h => sub h hx'
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
    simp [hy]

lemma soft_module (M : ModSh (sh X).deg0) : M.sheets.Soft := by
  refine Sheets.soft_of_cutoff fun _ _ hk hl hd => ?_
  obtain ⟨s,hs,hk',hl'⟩ := exists_deg0_bump (X:=X) hk hl hd
  exact ⟨fun x v => s x • v, fun U _ h => M.good_smul (hs U) h,
    fun x hx v => by simp only [hk' x hx, one_smul],
    fun x hx v => by simp only [hl' x hx, zero_smul]⟩

variable (X)
theorem soft : (sh X).cx.Soft := fun i => soft_module ((sh X).piece i)

end Form
end OAI.NumberTheory.Transcendence.Analytic
