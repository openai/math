module
public import OAI.NumberTheory.RankCircuits.Dynamo.AlmostPrinciple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Template

open Classical in
/-- Fraction of reimbursed d² charged per mean neighbor.
Active-active edges are paid from each side, so split the charge. -/
def share (e : Template) (u : Site) : 𝕜 := if e.On u then 1/4 else 1/2

@[legal] theorem legal_share : Legal share := by unfold share; legal

def total (e : Template) (r : ℝˢ) (f : Site → 𝕜) :=
  Scale.sumOn footprint (fun v => e.payment r v * f v)

@[legal] theorem legal_total : Legal total := by unfold total; legal

namespace Reversible
variable {e : Template} {r : ℝˢ} {s : 𝕜}

theorem moderate (h : e.Reversible r s) : ρ W ≼ₐ[s] 1 := by xrtrop [h.scale]

/-- Production inequality. Every active vertex v producing nonnegative f(v)
using budget difference (g-k), plus internal flows, charges at most
the global budget difference; through scale s. -/
theorem production (h : e.Reversible r s)
    (f g k : Site → 𝕜) (lg : Legal g) (lk : Legal k)
    (F : Site → Site → 𝕜) (lF : Legal F)
    (skew : ∀ v u, F v u + F u v = 0)
    (off : ∀ v u, ¬e.On u → F v u = 0)
    (nn : ∀ v, e.On v → 0 ≤ₐ[s] f v)
    (loc : ∀ v, e.On v → f v ≤ₐ[s] g v - k v + (e.dist r v).E (fun i => F v (e.wire v i)))
    {v} (t : e.On v) :
    e.payment r v * f v ≤ₐ[s] e.total r g - e.total r k := by
  classical
  rw [← add_zero (_ - _),
      ← h.good.divergence h.damp F lF skew off,
      ← Scale.sumOn_spike _ (h.good.mem t) (e.payment r v * f v)]
  unfold total
  have m : ρ (HFinset.card footprint) ≼ₐ[s] 1 := by xrtrop [h.scale,footprint_card]
  focus_sum; intro u
  by_cases a : e.On u
  · have d := loc u a; have n := nn u a
    split
    · subst u; xtrop
    xtrop
  rw [ite_eq_right (show v ≠ u from by rintro rfl; contradiction),payment_off a]
  xtrop

end Reversible
end Template
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

variable (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt)

def price (v : Site) :=
  D.toll e r f X v +
    (e.dist r v).E (fun i => e.share (e.wire v i) * D.spanCost e r f X v i)

/-- Weighted reimbursed cost with feedback. -/
def value := e.total r (D.price e r f X)

@[legal] theorem legal_price : Legal (@price A _ E V) := by unfold price; legal
@[legal] theorem legal_value : Legal (@value A _ E V) := by unfold value; legal

namespace Session
variable {D e r f X} {S : V.Pt} (h : D.Session S e r f X)
include h

theorem price_bounds {v} (t : e.On v) :
    0 ≤ D.price e r f X v ∧ D.price e r f X v ≤ ρ (W^7) := by
  unfold price
  constructor
  · focus_sum; intro i; unfold Template.share
    split <;> cash [h.span_nonneg t i]
  refine le_trans ?_ (h.charges t)
  focus_sum; intro i; unfold Template.share
  split <;> cash [h.span_nonneg t i]

theorem value_bounds :
    0 ≤ D.value e r f X ∧ D.value e r f X ≤ ρ (Q 3) := by
  have b (v) : 0 ≤ e.payment r v * D.price e r f X v ∧
      e.payment r v * D.price e r f X v ≤ 3 * ρ (W^7) := by
    by_cases t : e.On v
    · xtrop [h.price_bounds t]
    rw [Template.payment_off t]; rtrop
  unfold value Template.total
  constructor
  · focus_sum; exact fun v => (b v).1
  refine le_trans (b := Scale.sumOn footprint (fun _ => 3 * ρ (W^7))) ?_ ?_
  · focus_sum; exact fun v => (b v).2
  rw [Scale.sumOn_const footprint (3 * ρ (W^7))]
  rtrop [footprint_card]

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
