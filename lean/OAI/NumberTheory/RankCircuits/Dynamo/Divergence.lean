module
public import OAI.NumberTheory.RankCircuits.Dynamo.Conductance

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Weights

theorem E_swap (w : Weights) {g : Scale} {I : NSA.Obj.{0}} (s : HFinset I) [g.Light s]
    (f : Pin → I → g.R) (l : Legal f) :
    w.E (fun i => Scale.sumOn s (f i)) =
      Scale.sumOn s (fun v => w.E (fun i => f i v)) := by
  unfold E; focus_sum; intro; rfl

end Weights

namespace Template
open Classical

def adj (e : Template) (r : ℝˢ) (v u : Site) :=
  e.payment r v * (e.dist r v).E (fun i => if u = e.wire v i then 1 else 0)

@[legal] theorem legal_adj : Legal adj := by unfold adj; legal

namespace Good

variable {e : Template} {r : ℝˢ} {v u : Site} (h : e.Good)
include h

private theorem adj_on (d : Damp r) (t : e.On v) :
    e.adj r v u = ρ (e.weight r v *
      (e.dist r v).avg (fun i => if u = e.wire v i then 1 else 0)) := by
  let f (i : Pin) : ℝˢ := if u = e.wire v i then 1 else 0
  have b i : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> simp
  have p : 0 ≤ (e.dist r v).avg f := by focus_sum; exact fun i => (b i).1
  have q : (e.dist r v).avg f ≤ 1 := by focus_sum; exact fun i => (b i).2

  rw [adj,h.payment_on d t,
      Scale.res_mul (show topS.Mod (e.weight r v) by trop [h.weight d t])
        (show topS.Mod ((e.dist r v).avg f) by trop),
      Weights.res_avg (f:=f) _ (fun i => by trop [b i])]
  focus_sum; intro i; unfold f; split <;> simp

theorem adj_symm (d : Damp r) (t : e.On v) (s : e.On u) : e.adj r v u = e.adj r u v := by
  rw [h.adj_on d t,h.adj_on d s,h.symmetry t d s]

private theorem expand (f : Site → 𝕜) (l : Legal f)
    (off : ∀ u, ¬ e.On u → f u = 0) :
    e.payment r v * (e.dist r v).E (fun i => f (e.wire v i)) =
      Scale.sumOn footprint (fun u => e.adj r v u * f u) := by
  let G (i : Pin) (u : Site) := if e.wire v i = u then f (e.wire v i) else 0
  have lg : Legal G := by unfold G; legal
  have sp i : f (e.wire v i) = Scale.sumOn footprint (G i) := by
    by_cases t : e.On (e.wire v i)
    · exact (Scale.sumOn_spike _ (h.mem t) _).symm
    rw [off _ t]
    focus_sum; intro u; simp [G,off _ t]
  simp_rw [sp]
  rw [Weights.E_swap _ _ _ lg]
  focus_sum; intro u; unfold adj
  focus_sum; intro i
  by_cases t : u = e.wire v i
  · subst u; simp [G]
  simp [G,t,Ne.symm t]

theorem divergence (d : Damp r) (F : Site → Site → 𝕜) (l : Legal F)
    (skew : ∀ v u, F v u + F u v = 0)
    (off : ∀ v u, ¬e.On u → F v u = 0) :
    Scale.sumOn footprint (fun v =>
      e.payment r v * (e.dist r v).E (fun i => F v (e.wire v i))) = 0 := by
  simp_rw [fun v => h.expand (v:=v) (r:=r) (F v) (by legal) (off v)]
  have eq :
      Scale.sumOn footprint (fun v => Scale.sumOn footprint (fun u => e.adj r v u * F v u)) =
      Scale.sumOn footprint (fun u => Scale.sumOn footprint (fun v => e.adj r v u * F v u)) :=
    reval_comm _ _ (f:=fun v u => e.adj r v u * F v u) (by legal)
  apply (add_self_eq_zero.mp)
  conv_lhs => rhs; rw [eq]
  focus_sum; intro v; focus_sum; intro u
  have k := skew v u
  by_cases t : e.On v
  · by_cases s : e.On u
    · cash [h.adj_symm d t s]
    cash [off v u s]
  cash [off u v t]

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
