/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

set_option synthInstance.maxSize 4096

universe u
open Growth IPred

namespace IPred
open Classical

variable {I : Obj.{u}} {G : Scale} [G.Small I]

def cost (f : I → G.R) (s : IPred I) : G.R :=
  Scale.sum fun i => if i ∈ s then f i else 0

@[legal] theorem legal_cost :
    Legal (fun (I : Obj.{u}) [G.Small I] => cost (I:=I) (G:=G)) := by
  unfold cost; legal

@[simp] theorem cost_fullP (f : I → G.R) : cost f fullP = Scale.sum f := by
  simp [cost]



@[simp] theorem cost_emptyP (f : I → G.R) : cost f emptyP = 0 := by
  simp [cost]

theorem cost_plus {s : IPred I} {i : I} (hi : i ∉ s)
    (f : I → G.R) (hf : Legal f := by legal) :
    cost f (plus i s) = cost f s + f i := by
  have h := Scale.sum_add
    (f:=fun j => if j ∈ s then f j else 0)
    (g:=fun j => if i = j then f i else 0)
    (by legal) (by legal)
  unfold cost
  rw [Scale.sum_spike] at h
  rw [← h]
  congr 1; funext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj, Ne.symm hj]

end IPred

variable {I : Obj.{u}} {G g : Scale} [G.Small I]


theorem ipred_le_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) ≤ₐ[g.v] μ s + f i)
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ fullP ≤ₐ[g.v] μ emptyP + Scale.sum f := by
  have hk := ipred_telescope_thru hg (fun s => μ s - cost f s) (fun s i hi => by
    rtrop only [cost_plus hi f, h s i hi])
  rw [cost_fullP, cost_emptyP f] at hk
  rtrop only [hk]

theorem ipred_ge_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ s + f i ≤ₐ[g.v] μ (plus i s))
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ emptyP + Scale.sum f ≤ₐ[g.v] μ fullP := by
  have hk := ipred_telescope_thru hg (fun s => cost f s - μ s) (fun s i hi => by
    rtrop only [cost_plus hi f, h s i hi])
  rw [cost_fullP, cost_emptyP f] at hk
  rtrop only [hk]

theorem ipred_eq_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) =ₐ[g.v] μ s + f i)
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ fullP =ₐ[g.v] μ emptyP + Scale.sum f := by
  rtrop only [
    ipred_le_sum_thru hg μ f (fun s i hi => by rtrop only [h s i hi]),
    ipred_ge_sum_thru hg μ f (fun s i hi => by rtrop only [h s i hi])]

theorem ipred_le_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s + f i)
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ fullP ≤ μ emptyP + Scale.sum f := by
  rtrop only [ipred_le_sum_thru (le_refl G) μ f (fun s i hi => by rtrop only [h s i hi])]

theorem ipred_ge_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ s + f i ≤ μ (plus i s))
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ emptyP + Scale.sum f ≤ μ fullP := by
  rtrop only [ipred_ge_sum_thru (le_refl G) μ f (fun s i hi => by rtrop only [h s i hi])]

theorem ipred_eq_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) = μ s + f i)
    (hμ : Legal μ := by legal) (hf : Legal f := by legal) :
    μ fullP = μ emptyP + Scale.sum f := by
  rtrop only [ipred_eq_sum_thru (le_refl G) μ f (fun s i hi => by rtrop only [h s i hi])]

end OAI.NumberTheory.RankCircuits.NSA
