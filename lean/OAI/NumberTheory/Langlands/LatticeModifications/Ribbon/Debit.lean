module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Arc

/-!
# Peak debit (width formula)
Debits on the active side are evaluated using the **total clock span**
on the two slots (input before applying `S.clock.signed`).
No phase factor here.
Issuer can use this same amount even if the realizing stencil contact
bill is built anew with a different survey, e.g. for Booster phases.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}

/-- Read a clock vector in the stencil's panel order. -/
def row (q : l.Quake) (b : q.Balanced false)
    (x : S.clock.Panel → ℝ) : (q.oneShape false b).Panel → ℝ :=
  fun i => x ((q.arr false).panelEquiv i.2)

variable {b : q.Balanced false}

def drip (B : Brocade (q.oneShape false b)) (r : ℝ)
    (x : S.clock.Panel → ℝ) (z : ℝ) : ℝ :=
  r * B.form.vol (row q b x,z)

def debit (B : Brocade (q.oneShape false b)) (r : ℝ)
    (w : S.clock.Panel → ℝ) (j : ℝ)
    (x : S.clock.Panel → ℝ) (z : ℝ) : ℝ :=
  let T := q.oneShape false b
  r * charge T.panelDim (row q b w) (fun i => (xi T i,0)) B.form (row q b x,z) j



lemma debit_continuous {X : Type*} [TopologicalSpace X]
    (B : Brocade (q.oneShape false b)) (r : ℝ) (w : S.clock.Panel → ℝ)
    {j : X → ℝ} {x : X → S.clock.Panel → ℝ} {z : X → ℝ}
    (hj : Continuous j) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun t => debit B r w (j t) (x t) (z t)) :=
  let h : Continuous (fun t => row q b (x t)) := continuous_pi fun _ =>
    (continuous_apply _).comp hx
  continuous_const.mul (charge_continuous _ _ _ _ (h.prodMk hz) hj)

lemma debit_zero (B : Brocade (q.oneShape false b))
    {m : ℕ} (dim : (q.oneShape false b).dim = m + m) (hm : 0 < m)
    (tips : B.form.Tips m) (r) (w) (j x) :
    debit B r w j x 0 = 0 := by
  let T := q.oneShape false b
  obtain ⟨g,_,pos,_⟩ := charge_excLead T.panelDim (row q b w) (xi T)
    B.form (m := m) (fun ls len => tips ls (by omega)) j
  exact mul_eq_zero_of_right _ (by simpa [ne_of_gt hm] using pos 1 zero_lt_one (row q b x) 0)

open Exchange.Rink

variable {s : Spire l} (a : Airspace s) (B : Brocade a.shape)

lemma loss_debit (ha : a.Valid) (r j : ℝ) : loss a B r j = debit B r s.w j := by
  ext
  rw [loss,Brocade.discharge, funext ha.panel_speed]
  rfl

/-- Supply any valid realization of the stencil's speed vector to
obtain lead at the calendar debit. -/
lemma debit_excLead (ha : a.Valid) {m : ℕ} (dim : a.shape.dim = m + m)
    (tips : B.form.Tips m) (r j : ℝ) :
    ExcLead (m+m) m (roll s j) (drip B r) (debit B r s.w j) :=
  loss_debit a B ha r j ▸ loss_excLead a B ha dim tips r j

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
