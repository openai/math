module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Tangential
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Shade

/-!
# Leading arcs

Use width vector on Clock panel space, with sign.
Roll coefficient = tooth prefactor for fixed aperture.
Both volume and exception arcs use dimensions summed
over the panel clocks. Scale unary and peak volumes
without densities here; exception can incorporate leg.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Wall ClockData Exchange.Rink

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p}

def roll (s : Spire l) (j : ℝ) : ℝ :=
  factor S.clock.dim s.w j

def unary (S : FieldSetup K) (x : S.clock.Panel → ℝ) : ℝ :=
  S.clock.volume (S.clock.signed x)

def gross (s : Spire l) (j : ℝ) (x : S.clock.Panel → ℝ) : ℝ :=
  S.clock.contact s.w (S.clock.signed x) j

lemma gross_lead (s : Spire l) (hw : ∀ i, s.w i ≠ 0) (j : ℝ) :
    Lead S.clock.totalDim (roll s j) (unary S) (gross s j) := by
  obtain ⟨b,c,q,zero⟩ := clock_lead _ _ hw j
  refine ⟨fun u x => b u (S.clock.signed x),
    c.comp (continuous_fst.prodMk ((S.clock.signed.continuous_of_finiteDimensional).comp
      continuous_snd)), ?_, fun x => zero _⟩
  intro u hu x
  rw [gross,map_smul,q _ hu]

variable {s : Spire l} (a : Airspace s) (B : Brocade a.shape)

def solo (r : ℝ) (x : S.clock.Panel → ℝ) (z : ℝ) : ℝ :=
  r * B.form.vol (x ∘ a.panel,z)

def loss (r j : ℝ) (x : S.clock.Panel → ℝ) (z : ℝ) : ℝ :=
  r * B.discharge a.fan (x ∘ a.panel) z j

lemma factor_roll (ha : a.Valid) (j : ℝ) :
    factor a.shape.panelDim a.fan.speed j = roll s j := by
  have pd (i) : a.shape.panelDim i = S.clock.dim (a.panel i) :=
    (s.q.arr false).panelDim_eq _
  rw [factor,roll,factor]
  congr 1
  · rw [Fintype.sum_equiv a.panel _ _ pd]
  · refine Fintype.prod_equiv a.panel _ _ fun i => ?_
    rw [pd,ha.panel_speed]

lemma loss_excLead (ha : a.Valid) {m : ℕ} (dim : a.shape.dim = m + m)
    (tips : B.form.Tips m) (r j : ℝ) :
    ExcLead (m+m) m (roll s j) (solo a B r) (loss a B r j) := by
  obtain ⟨g,c,pos,zero⟩ := charge_excLead a.shape.panelDim a.fan.speed (xi a.shape)
    B.form (m := m) (fun ls len => tips ls (by omega)) j
  refine ⟨fun u x z => r * g u (x ∘ a.panel) z, ?_, ?_, ?_⟩
  · refine continuous_const.mul (c.comp (continuous_fst.prodMk
      (Continuous.prodMk ?_ continuous_snd.snd)))
    exact continuous_pi fun i => (continuous_apply _).comp continuous_snd.fst
  · intro u h x z
    rw [loss,mul_left_comm, mul_left_comm (_^m) r, ← dim]
    exact congrArg (r*·) (pos u h (x ∘ a.panel) z)
  · intro x z
    rw [mul_left_comm,zero,factor_roll _ ha,mul_left_comm,solo]

lemma discharge_zero {R : Roster} {T : Shape R} (B : Brocade T) (f : Fan T)
    {m : ℕ} (dim : T.dim = m + m) (hm : 0 < m)
    (tips : B.form.Tips m) (x) (j) : B.discharge f x 0 j = 0 := by
  obtain ⟨g,_,pos,_⟩ := charge_excLead T.panelDim f.speed (xi T)
    B.form (m := m) (fun ls len => tips ls (by omega)) j
  simpa [ne_of_gt hm,Brocade.discharge] using pos 1 zero_lt_one x 0

lemma loss_continuous (r j x) : Continuous (loss a B r j x) :=
  continuous_const.mul (charge_continuous _ _ _ _
    (continuous_const.prodMk continuous_id') continuous_const)

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
