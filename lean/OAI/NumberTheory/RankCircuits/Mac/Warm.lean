module
public import OAI.NumberTheory.RankCircuits.Mac.Takeoff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]
variable (D : Instrument E V)

def ignitionCost (f : Fuel) (X : V.Pt) :=
  D.fire f (D.spark f X) + (D.spark f X).d X ^ 2/2

def WarmLaunch (S : V.Pt) : Prop :=
  ∀ {p X}, D.Trail p S X → ∀ {f}, p.Fresh f → f.OK →
    |2 * D.ignitionCost f X - topS.res (f.debit E)| ≤ topS.res (U^1620)

variable {D} {S X : V.Pt}

theorem warmLaunch_of_contracts (t : D.Trade S) (l : D.LiftOff S)
    (cool : D.Cooling) : D.WarmLaunch S := by
  intro p X h f fr ok
  obtain ⟨Y,_,hy,_⟩ := h.liftOff l cool ok.swing (a:=0) (by rtrop)
  have lo := t.lower h fr (h.spark_full ok)
  have m : (2:topS.R) ≤ topS.res (U^1620) := by rtrop
  cash [D.spark_gap f X Y, (D.fire f).nonneg (D.spark f X)]
    unfold [CheapSpark,debt,ignitionCost]

open Ramp

theorem WarmLaunch.unary {p} (w : D.WarmLaunch S) (h : D.Trail p S X)
    {r} (fresh : r ∉ p.rows) {t u : ℝˢ}
    (hu : |u| ≤ clockCap) (ht : |t| ≤ clockCap)
    (o : u ≤ t) (small : t-u ≤ U) :
    D.ignitionCost (.one r u) X ≤ D.ignitionCost (.one r t) X + topS.res (U^1700) := by
  have l := w h (f:=.one r u) (by simpa) (by simpa)
  have n := w h (f:=.one r t) (by simpa) (by simpa)
  simp only [Fuel.debit_one] at l n
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  have dif := maskP_shift E r t u
  have b : demand E r u ≤ demand E r t + U^1040 :=
    invoice_debit E (by trop) hi (by cash) (by trop)
  have m (s) (hs : |s| ≤ clockCap) : topS.Mod (demand E r s) :=
    by trop only [demand_stageBase E r hs]
  have b' : topS.res (demand E r u) ≤ topS.res (demand E r t + U^1040) := by
    apply (Scale.res_le_iff (m u hu) (by trop only [m t ht])).mpr
    trop only [b]
  rw [Scale.res_add (m t ht) (by trop only)] at b'
  have k : 2 * topS.res (U^1620) + topS.res (U^1040) ≤
      2 * topS.res (U^1700) := by rtrop only
  cash only [b',k,l,n]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
