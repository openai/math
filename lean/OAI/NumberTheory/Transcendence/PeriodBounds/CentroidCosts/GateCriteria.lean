module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Row
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ElementaryActions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SingleSite
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Factorization

/-!
# Gate criteria

Recognition from pitch profiles (both fires, and between distinct
registers); also Mov hedge formulas via kilning tariff.
As in PeriodRelations MatrixIso `Keys`, `Bounds` for the archimedean endomorphism
version; here adapt that SVD argument jointly across both places.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Matrix OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology
open scoped BigOperators

variable {ι : Type}

section
variable {m : ValuedScale ι} {X Y : Safe m}

private theorem fresh_OK {A : Mats Y.toFrame X}
    (h : ∀ i, m.fire.Fresh (A i))
    (e : ∀ i, Fintype.card (X i) = Fintype.card (Y i)) : ∃ B, AdmissibleGate.OK m X Y A B := by
  choose B k u using fun i => (h i).has_retract.2
  exact ⟨B, .tight u (fun i => (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (e i).symm)).mp (u i))
    (.of_on (.of_forall fun i => (h i).has_retract.1))
    (.of_on (.of_forall k))⟩
public theorem Twist.ok_pitched (g : Twist X Y) {p : ∀ i, Y i → ℝ}
    (h : ∀ i, m.fire.Pitched (g.mat i) (p i))
    (a : MatrixIso.Admissible m.U Y.toFrame (fun i j => m.t i * p i j)) :
    AdmissibleGate.OK m X Y g.mat g.back := by
  choose L R l r c using fun i => ValuationType.pitches.mp (h i)
  obtain ⟨_,lk⟩ := fresh_OK (X := Y) (Y := Y) l fun _ => rfl
  obtain ⟨_,rk⟩ := fresh_OK (X := X) (Y := Y) r g.card_eq
  let z (i : ι) (j : Y i) := m.fire.exactKey (p i j)
  have e : AdmissibleGate.score m Y z = fun i j => m.t i * p i j := by
    ext i j
    simp [AdmissibleGate.score, ValuedScale.v, z]
  rw [←e] at a
  have dk := AdmissibleGate.OK.dial z (fun _ _ => ValuationType.key_ne _) a
  have k := rk.seq (dk.seq lk)
  rw [←show g.mat = _ from funext c] at k
  convert k using 1
  funext i
  calc
    _ = g.back i * 1 := (Matrix.mul_one _).symm
    _ = _ := by rw [← k.forward i, ← Matrix.mul_assoc, g.backward, Matrix.one_mul]

public theorem Mov.pitch_bound (g : Mov X Y) {p : ∀ i, Y i → ℝ}
    (h : ∀ᶠ i in m.U, m.fire.Pitched (g.mat i) (p i)) :
    ∃ R : ℝ, ∀ᶠ i in m.U, ∀ j, |m.t i * p i j| ≤ R := by
  obtain ⟨R,k⟩ := g.common_limit
  refine ⟨R, ?_⟩
  filter_upwards [h,k] with i hi ki j
  rw [abs_mul, abs_of_pos (m.t_pos i)]
  exact (le_div_iff₀' (m.t_pos i)).mp (hi.abs_le ki.1 (g.forward i) ki.2 j)

public theorem Mov.pitch_pow_bound (g : Mov X Y) {p : ∀ i, Y i → ℝ}
    (h : ∀ᶠ i in m.U, m.fire.Pitched (g.mat i) (p i)) (k : ℕ) :
    ∃ L : ℝ, ∀ᶠ i in m.U, 𝔼 j, (m.t i * p i j) ^ k ≤ L := by
  obtain ⟨R,kR⟩ := g.pitch_bound h
  refine ⟨R ^ k, kR.mono fun i hi => ?_⟩
  have e (j) : (m.t i * p i j) ^ k ≤ R ^ k :=
    le_trans (le_abs_self _) (by rw [abs_pow]; gcongr; exact hi j)
  exact Finset.expect_le Finset.univ_nonempty fun j _ => e j

public theorem ValuationType.Pitched.mean {A : Type} [Fintype A] [DecidableEq A]
    {f : ValuationType} {M : Matrix A A ℂ} {p : A → ℝ} (h : f.Pitched M p) (t : ℝ) :
    (𝔼 i, t * p i) = t * Real.log (f.v M.det) / Fintype.card A := by
  rw [←ValuationType.rowLog_square, h.rowLog_eq, Finset.expect_eq_sum_div_card, Finset.mul_sum]
  rfl

public theorem Twist.pitched (g : Twist X Y) :
    ∃ p : ∀ i, Y i → ℝ, ∀ i, m.fire.Pitched (g.mat i) (p i) :=
  Classical.axiomOfChoice fun i => m.fire.pitched (g.surj i)

public theorem Mov.Flat.ok {g : Mov X X} (a : g.Flat) :
    AdmissibleGate.OK m X X g.mat g.back := by
  obtain ⟨_,h⟩ := g.pitched
  exact g.ok_pitched h ⟨Tendsto.congr (fun i => ((h i).mean _).symm) a,
    g.pitch_pow_bound (.of_forall h) 2⟩

end

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

section
variable [Hot] (C : PriceSystem ι) {X Y : Safe C.mood}

public theorem Twist.hedge_le (g : Twist X Y) {L : ℝ} (h : C.Tariff g.mat L) :
    g.move C (zeroPt C X) ≤ shift (zeroPt C Y) L :=
  AmbientLattice.push_le.mpr (AtomicWire.zeroPt_arrow C _ _ _ h)

public theorem Twist.hedge (g : Twist X Y) {L : ℝ} (h : C.Tariff g.mat L)
    (k : C.Tariff g.back L) :
    Strip (g.move C (zeroPt C X)) (zeroPt C Y) L := by
  refine ⟨g.hedge_le C h, ?_⟩
  rw [← g.inv.move_le_move C, move_shift, move_inv_move]
  exact g.inv.hedge_le C k

public theorem Twist.fixes_tight (g : Twist X Y)
    (h : AdmissibleGate.Tight C.mood g.mat) (k : AdmissibleGate.Tight C.mood g.back) :
    g.move C (zeroPt C X) = zeroPt C Y := by
  simpa using (g.hedge C (L := 0) h k)

public theorem Mov.always_active (g : Mov X Y) : g.Active C := by
  obtain ⟨L,l⟩ := g.common_limit
  rw [eventually_and] at l
  exact (g.hedge C (.of_on l.1) (.of_on l.2)).symm.same (zeroPt C Y)

end

section
variable [ClosureTheory] [DisplacementTheory] (C : PriceSystem ι) {X Y : Safe C.mood} {σ : Kind}

public theorem Mov.act_hedge (g : Mov X Y) {L : ℝ}
    (h : ∀ᶠ i in C.U, C.fire.On (g.mat i) (Real.exp (L / C.t i)) ∧
      C.fire.On (g.back i) (Real.exp (L / C.t i))) :
    Strip (g.act C (zoneO σ C X)) (zoneO σ C Y) L :=
  g.hedge C (.of_on (eventually_and.mp h).1) (.of_on (eventually_and.mp h).2)

end

end OAI.NumberTheory.Transcendence.PeriodBounds
