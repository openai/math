/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Trade
public import OAI.NumberTheory.RankCircuits.Dynamo.Sensitivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

namespace Session

variable {D} {S X Y : V.Pt} {e : Template} {r : ℝˢ} {f g : Fuel} {s : 𝕜}
variable (h : D.Session S e r f X) (k : D.Session S e r g Y)

include k in
theorem map_trade (rv : e.Reversible r s) (base : f.base E = g.base E)
    (L : V.Pt → V.Pt) (l : Legal L) (root : L X = Y)
    (lip : ∀ a b, (L a).d (L b) ≤ a.d b)
    (fee : ∀ v, e.On v →
      D.cost (e.tag r g v) (L (D.run e r f X v)) ≤ₐ[s] D.toll e r f X v) :
    D.NetTrade s e r f g X Y (fun v u => (L (D.run e r f X v)).d (D.run e r g Y u)) where
  reversible := rv
  legal_z := by legal
  quad {v u} _ _ := by
    generalize D.run e r f X v = a, D.run e r f X u = b
    generalize D.run e r g Y v = c, D.run e r g Y u = d
    xtrop [(L a).d_quad c (L b) d,lip a b,(L b).d_comm c]
  triangle {v} _ u := by
    generalize L (D.run e r f X v) = a
    generalize D.run e r g Y v = b, D.run e r g Y u = c
    trop [a.d_triangle b c,b.d_triangle a c,a.d_comm b]
  boundary {v} _ i off := by
    rw [spanCost,D.run_off r f X off,D.run_off r g Y off,← root,
        Template.refund,ite_eq_right off,Template.refund,ite_eq_right off,rebate,rebate,base]
    xtrop [lip (D.run e r f X v) X]
  local_gap {v} t := by
    have b := k.gap t (L (D.run e r f X v))
    rw [Pt.d_comm (D.run e r g Y v)] at b
    unfold fid at b
    unfold surplus
    atom_sum
    xtrop [fee v t]

include h

theorem clock_value_le (k : D.Session S e r g X)
    (rv : e.Reversible r s) {δ} (c : ClockClose δ f g) (d : ρ δ ≺ₐ[s] 1) :
    D.value e r g X ≤ₐ[s] D.value e r f X := by
  refine (k.map_trade rv (c.cooler.base E) (fun x => x) (by legal) rfl
    (fun _ _ => le_rfl) ?_).value_le
  intro v t
  xrtrop [k.cost_clock h c.symm t,h.toll_le t,rv.moderate]
    unfold [toll]

theorem clock_value (k : D.Session S e r g X)
    (rv : e.Reversible r s) {δ} (c : ClockClose δ f g) (d : ρ δ ≺ₐ[s] 1) :
    D.value e r f X =ₐ[s] D.value e r g X :=
  (k.clock_value_le h rv c.symm d).antisymm (h.clock_value_le k rv c d)

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
