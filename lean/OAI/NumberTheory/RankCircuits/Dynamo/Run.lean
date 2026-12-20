/- Changed for OAI.NumberTheory.EllipticRank: freeze contract on Foot. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Play
public import OAI.NumberTheory.RankCircuits.Dynamo.ScaleTag

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

local instance : Nonempty Site := ⟨inlet⟩

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)
variable (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt)

open Classical in
def update (Y : Foot → V.Pt) (u : Foot) : V.Pt :=
  let v := ival u
  if e.Good ∧ Damp r ∧ e.On v then
    (D.cost (e.tag r f v)).prox (e.dist r v) (fun p => Y (foot (e.wire v p)))
  else X

@[legal] theorem legal_update : Legal (@update A _ E V) := by
  unfold update Template.Good; legal

/-- Oscillator execution. -/
def run (v : Site) : V.Pt := frozen (D.update e r f X) (foot v)


private theorem contracts (b) (nn : 0 ≤ b) (bx : X.box b) :
    Contracts (D.update e r f X) b (fun v => e.life (ival v) + 1) where
  nonneg := nn
  box _ hY v := by
    simp only [update]
    split
    · exact (Loss.stable _ _).box _ (fun _ => hY _)
    exact bx
  lo v := by cash [(e.life_bounds (ival v)).1]
  strict Y Z k pos ub u := by
    let v := ival u
    simp only [update]; split
    · rename_i h
      obtain ⟨h,d,t⟩ := h
      refine lt_of_le_of_lt ((Loss.stable _ _).d _ _) ?_
      have a : (e.dist r v).E (fun p => (Y (foot (e.wire v p))).d (Z (foot (e.wire v p)))) ≤
          ((e.dist r v).E (fun p => e.life (e.wire v p))+1) * k := by
        focus_sum
        intro i
        simpa only [h.foot_wire t] using ub (foot (e.wire (ival u) i))
      cash [h.life_step d t]
    simp only [Pt.d_self]
    cash [(e.life_bounds v).1]

section
variable {I : NSA.Obj.{3}} {D : I → Instrument E V}
    {e : I → Template} {r : I → ℝˢ} {f : I → Fuel} {x : I → V.Pt}

@[rich] theorem rich_cost_prox
    {d : I → Tag} {w : I → Weights} {z : I → Pin → V.Pt}
    (h : Petit D) (l : Petit d) (k : Petit w) (r : ∀ p, Richly (fun i => z i p)) :
    Richly (fun i => ((D i).cost (d i)).prox (w i) (z i)) := by
  unfold cost dense band
  exact Power.rich_prox h (by rich) k r

@[rich] theorem rich_update {y : I → Foot → V.Pt}
    (h : Petit D) (e₁ : Petit e) (r₁ : Petit r) (f₁ : Petit f)
    (x₁ : Richly x) (y₁ : Richly y) :
    Richly (fun i => (D i).update (e i) (r i) (f i) (x i) (y i)) := by
  unfold update Template.Good
  rich

@[rich] theorem rich_run {v : I → Site}
    (h : Petit D) (e₁ : Petit e) (r₁ : Petit r) (f₁ : Petit f)
    (x₁ : Richly x) (v₁ : Petit v) :
    Richly (fun i => (D i).run (e i) (r i) (f i) (x i) (v i)) := by
  obtain ⟨b,p,t⟩ := Pt.bounded_large (by legal) x₁.legal
  exact (Contracts.family (fun i => (D i).update (e i) (r i) (f i) (x i)) b p _
    (by rich) (by rich) (fun i => contracts _ _ _ _ _ _ p (t i)) (by rich)).1.eval
      (k:=fun i => foot (v i)) (by rich)
end

@[legal] theorem legal_run : Legal (@run A _ E V) := by
  legal_intro P D hD e he r hr f hf X hX v hv
  apply plot_iff_legal.mpr
  apply Richly.legal
  rich

private theorem fixed (v) :
    D.run e r f X v = D.update e r f X (frozen (D.update e r f X)) (foot v) := by
  obtain ⟨b,p,t⟩ := X.exists_box
  exact congrFun ((contracts D e r f X b p t).fixed (by legal) (by legal) (by rich)).1 _

theorem run_box (v) {b} (p : 0 ≤ b) (t : X.box b) : (D.run e r f X v).box b :=
  ((contracts D e r f X b p t).fixed (by legal) (by legal) (by rich)).2 _

variable {e} {v : Site}

theorem run_off (t : ¬e.On v) : D.run e r f X v = X := by
  rw [fixed]
  by_cases h : e.Good
  · simp [update,h.foot_iff,t]
  simp [update,h]

@[simp] theorem run_inlet : D.run e r f X inlet = X := D.run_off _ _ _ e.inlet_off

variable {r}

theorem run_on (h : e.Good) (d : Damp r) (t : e.On v) :
    D.run e r f X v =
      (D.cost (e.tag r f v)).prox (e.dist r v) (fun p => D.run e r f X (e.wire v p)) := by
  conv_lhs => rw [fixed]
  simp only [update]
  rw [atFoot (h.mem t),ite_eq_left ⟨h,d,t⟩]
  rfl

theorem run_d (Y : V.Pt) (h : e.Good) (d : Damp r) (v) :
    (D.run e r f X v).d (D.run e r f Y v) ≤ X.d Y := by
  apply h.principle d (fun v => (D.run e r f X v).d (D.run e r f Y v)) (by legal)
  · intro v t
    rw [D.run_off r f X t,D.run_off r f Y t]
  intro v t
  rw [D.run_on f X h d t,D.run_on f Y h d t]
  exact (Loss.stable _ _).d ..

theorem run_eq (h : e.Good) (d : Damp r) (Y : Site → V.Pt) (l : Legal Y)
    (base : ∀ v, ¬e.On v → Y v = X)
    (step : ∀ v, e.On v →
      Y v = (D.cost (e.tag r f v)).prox (e.dist r v) (fun p => Y (e.wire v p))) :
    D.run e r f X = Y := by
  have k := h.principle d (fun v => (D.run e r f X v).d (Y v)) (by legal) 0
    (fun v t => by rw [D.run_off r f X t, base _ t, Pt.d_self])
    (fun v t => by
      rw [D.run_on f X h d t,step _ t]
      exact (Loss.stable _ _).d ..)
  funext v
  rw [← Pt.d_eq_zero]
  cash [k v]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
