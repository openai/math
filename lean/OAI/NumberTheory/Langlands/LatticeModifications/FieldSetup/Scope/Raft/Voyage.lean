module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.SheetIn

/-!
# Through all passes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open MGL Tags.String Gale Wall
open Rig (mark Majorant Separated sun Ledger Writable Ball)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : l.Raft} {z : S.Timbre p}

local notation "Label" => AutoSpace S.n F

namespace Manifest

variable {u : AutoSpace S.n F → a.String z → ℝ} {C floor : ℝ} (m : Manifest u C floor)
  {e : AutoSpace S.n F} {x : a.String z}
  {w : l.Helm} {b : l.Turn}

def Offing (d μ : ℝ) : Prop :=
  ∃ w : l.Helm, w.High ∧ ∃ e ∈ m.live ∩ m.A w, ∃ x,
    Synch d (a.root z) x ∧ u e x - floor ≤ S.fund p C * (m.h + μ)

variable [MatchAPI]

private lemma circuit (P : l.Pass) (eq : P.h = m.h)
    (row : m.Offing P.d P.μ) : m.Offing (4*P.d) (2*P.μ) := by
  obtain ⟨w, high, e, he, x, close, low⟩ := row
  have start : m.Embarked w P ∅ :=
    ⟨e, he, x, (a.box_uniform.mpr close).mono (fun _ => (P.report_empty _).le)
      (by simp [tick, Pass.aux]), by simpa [tick, P.purse_zero, eq] using low⟩
  obtain ⟨v, D, hi, full, e', he', y, box, cost⟩ := Helm.walk (fun w D => m.Embarked w P D)
    high start (fun w D k course here fresh =>
      m.game ⟨P, w, D, k, course, here, fresh⟩ eq)
  refine ⟨v, hi, e', he', y, a.box_uniform.mp (box.mono
    (fun r => P.report_high (full _)) (P.aux_high full).ge), cost.trans ?_⟩
  simpa only [eq] using P.purse_le m.hC (tick_le D)

private lemma loop (n : ℕ)
    (start : m.Offing (m.h*((2:ℝ)⁻¹^n)^2) (m.h*(2:ℝ)⁻¹^n)) :
    m.Offing m.h m.h := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have hp := m.pos
    have le : (2:ℝ)⁻¹^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let P : l.Pass := ⟨m.strong, m.h, m.h*2⁻¹^(n+1), m.h*(2⁻¹^(n+1))^2,
      by positivity, by positivity,
      mul_le_of_le_one_right hp.le le,
      mul_le_of_le_one_right hp.le (pow_le_one₀ (by positivity) le),
      by ring⟩
    have step := m.circuit P rfl start
    dsimp [P] at step
    rw [pow_succ] at step
    apply ih
    convert step using 1 <;> ring

open Filter _root_.Topology

lemma journey (high : w.High) (he : e ∈ m.live ∩ m.A w)
    {d} (pos : 0 < d) (close : Synch d (a.root z) x)
    (low : u e x ≤ floor + S.fund p C * m.h) :
    m.Offing m.h m.h := by
  have limit : Tendsto (fun n : ℕ => m.h*((2:ℝ)⁻¹^n)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).pow 2).const_mul m.h
  obtain ⟨n, le⟩ := (limit.eventually (ge_mem_nhds pos)).exists
  refine m.loop n ⟨w, high, e, he, x, close.mono le, (sub_le_iff_le_add'.mpr low).trans ?_⟩
  have hp := m.pos
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (S.fund_pos p m.hC).le

open Classical

lemma land (off : m.Offing m.h m.h) {T} (large : m.h ≤ T) :
    ∃ w, ∃ e ∈ m.live ∩ m.A w, ∃ y,
      Synch T (a.root z) y ∧ u e y ≤ floor + (8*S.fund p C) * T := by
  obtain ⟨w, -, e, he, x, close, low⟩ := off
  have hp := m.pos
  have tp := hp.trans_le large
  obtain ⟨g⟩ := sun (show Separated ({0} : Finset (K p)) 1 by constructor <;> simp)
    (half_pos hp) tp (L' := 3*m.h/4) (by linarith) (R' := 2*T) (by linarith)
  let δ (t : g.X.Pt) := if ‖t g.T‖ ≤ Real.exp (-T) then T else m.h/4
  let wgt := Rig.liftB l g.X g.T
  have cle : Clear z (m.h/4) := m.clear.mono
    ((by linarith : m.h/4 ≤ m.h).trans (le_mul_of_one_le_left hp.le
      (S.swing_one.trans (S.octaveWind_ge p))))
  obtain ⟨y, ride, center, out⟩ := sheet_in m.hull (by positivity) (by linarith) cle close
    wgt g.t (by rw [Rig.liftB_eval, g.origin]) δ
    (fun t => by unfold δ; split <;> linarith) (fun t => by
      rw [Rig.liftB_eval]
      unfold δ
      split
      · rename_i h
        exact h.trans (Real.exp_le_exp.mpr (by linarith))
      · exact (g.outer t).trans (Real.exp_le_exp.mpr (by linarith)))
  have fees := m.tickets _ _ he
  have fp := S.fund_pos p m.hC
  obtain ⟨t, ⟨v, hv, ht⟩, cost⟩ := g.pick
    (fees.2 (mul_pos (S.octaveWind_pos p) hp).le _ _ _ ride (fun t => (out t).1))
    (fun t _ _ => fees.1 _ (out t).1) (mul_pos fp tp)
  rw [Finset.mem_singleton.mp hv, sub_zero] at ht
  rw [center, mul_zero, mul_zero, add_zero, Finset.card_singleton, Nat.cast_one, one_mul] at cost
  have acc : u e (y t) - floor ≤
      (1 + T / (m.h/2)) * (S.fund p C * (m.h+m.h)) + S.fund p C * T :=
    cost.le.trans (by gcongr)
  have rate := div_mul_cancel₀ T (half_pos hp).ne'
  refine ⟨w, e, he, y t, (out t).2.mono (by simp [δ, ht]), ?_⟩
  linarith only [acc, congrArg (fun x => S.fund p C * x) rate,
    mul_le_mul_of_nonneg_left large fp.le, mul_pos fp tp]

end Manifest
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
