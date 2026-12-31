module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Rates
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-! # Leading terms -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Wall Supply
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}


private theorem legParity {n : ℕ} {E L : Type} [Fintype L]
    (A : Arrangement n E L) {σ : Equiv.Perm E} (h : Neutral σ A.word) :
    Even (Fintype.card L) := by
  classical
  have aux (xs : List L) : Even ((xs.length : ℤ) +
      Step.chargeSum (xs.map A.step) (fun _ => 1)) := by
    induction xs with
    | nil => exact ⟨0, rfl⟩
    | cons x xs ih =>
      change Even (((xs.length + 1 : ℕ) : ℤ) +
        (1 * (A.step x).charge + Step.chargeSum (xs.map A.step) (fun _ => 1)))
      have pair : Even (1 + 1 * (A.step x).charge) := by
        rw [Step.charge,A.rank_one]; split <;> decide
      rw [Nat.cast_add, Nat.cast_one]
      simpa only [add_assoc, add_left_comm, add_comm] using pair.add ih
  have e : A.order.toFinset = .univ := by ext x; simp [A.mem]
  rw [← Finset.card_univ, ← e, List.toFinset_card_of_nodup A.nodup]
  apply (Int.even_coe_nat _).mp
  specialize aux A.order
  rw [←Arrangement.word, h (fun _ => 1) (fun _ => rfl), add_zero] at aux
  exact aux

theorem parity (g : Rise l Unit) :
    Even (∑ i, S.clock.dim (.inl i)) := by
  change Even (∑ _i : S.Leg, (S.n - 1))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact (legParity (g.arr g.base ()) (g.neutral () false)).mul_right _

set_option backward.isDefEq.lazyProjDelta false

open Rates Exchange.Rink
variable (r : Rates g) {m : ℕ}

theorem Rates.κ_eq : r.κ = r.σ * Ribbon.factor S.clock.dim r.speed 1 := by
  unfold Rates.κ ClockData.kappa Rates.σ Ribbon.factor Vol.dp
  rw [div_eq_mul_inv, mul_inv, one_pow, smul_eq_mul]
  unfold ClockData.totalDim
  ring

theorem Rates.κ_arranged : r.κ = r.σ *
    Ribbon.factor (g.shape g.base).panelDim (arrange g r.speed) 1 := by
  let e := (g.panel g.base).trans ((Equiv.prodComm _ _).trans (Equiv.prodUnique _ Unit))
  have pd (i) : (g.shape g.base).panelDim i = S.clock.dim (e i) :=
    (g.arr g.base i.1).panelDim_eq _
  rw [r.κ_eq]; congr 1; symm
  rw [Ribbon.factor,Ribbon.factor,Fintype.sum_equiv e _ _ pd]
  congr 1
  exact Fintype.prod_equiv e _ _ fun i => by rw [pd]; rfl

theorem Rates.OK.total {r : Rates g} (h : r.OK m) : S.clock.totalDim = m + m := by
  simpa [Rise.dim] using h.dim

theorem Rates.OK.positive {r : Rates g} (h : r.OK m) : 0 < r.κ :=
  S.clock.kappa_pos _ h.pos

theorem Rates.OK.lead {r : Rates g} (h : r.OK m) :
    Lead (m+m) r.κ r.unary r.peak := by
  obtain ⟨b,c,p,z⟩ := Ribbon.clock_lead S.clock r.speed (fun i => (h.pos i).ne') 1
  refine ⟨fun u x => r.σ ^ 2 * b u (S.clock.signed x),
    continuous_const.mul (c.comp (continuous_fst.prodMk
      (S.clock.signed.continuous_of_finiteDimensional.comp continuous_snd))), ?_, ?_⟩
  · intro u hu w
    simp only [peak,map_smul]
    rw [mul_left_comm, ← h.total, p _ hu]
  · intro w
    dsimp only
    rw [z, S.clock.volume_signed (parity g), r.κ_eq, unary]
    ring

theorem Rates.OK.exc {r : Rates g} (h : r.OK m) (s : ℝ) :
    ExcLead (m+m) m r.κ (r.drip s) (r.debit s) := by
  obtain ⟨b,c,p,z⟩ := Ribbon.charge_excLead (g.shape g.base).panelDim
    (arrange g r.speed) (Ribbon.xi _) r.weave.form (m := m)
    (fun ls len => h.tips ls (by rw [h.dim] at len; omega)) 1
  refine ⟨fun u w y => r.σ ^ 2 * (s * b u (arrange g w) y), ?_, ?_, ?_⟩
  · refine continuous_const.mul (continuous_const.mul
      (c.comp (continuous_fst.prodMk (Continuous.prodMk ?_ continuous_snd.snd))))
    exact continuous_pi fun i => (continuous_apply _).comp continuous_snd.fst
  · intro u hu w y
    unfold debit; dsimp only
    rw [mul_left_comm, mul_left_comm (_^_) s,
      mul_left_comm (y^_), mul_left_comm (y^_) s, ← h.dim]
    exact congrArg (fun t => r.σ ^ 2 * (s * t)) (p _ hu (arrange g w) y)
  · intro w y
    rw [mul_left_comm, mul_left_comm (_^_) s, z, r.κ_arranged]
    unfold drip
    dsimp only
    ring

lemma Rates.drip_mass (s : ℝ) w z : r.drip s w z = s * r.drip 1 w z := by
  unfold drip
  ring

lemma Rates.debit_mass (s : ℝ) w z : r.debit s w z = s * r.debit 1 w z := by
  unfold debit
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
