module

import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Binary
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Comparing reference states before and after relabeling

The scaled cost of aligning the representatives and correcting the carry
errors tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet Topology

section
open Circuit Calibration Presentation

/-- Naturality of reading blocks from bands. No additivity hypothesis. -/
lemma Calibration.Plan.readout_embed (p : Plan) (X Y : ℕ → Type)
    [∀ k, Alphabet (X k)] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Alphabet (Y k)] [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
    (n : ℕ) (e : X n ≃ Y n) :
    (p.pattern n).embed e ⨟ p.readout Y n =
      p.readout X n ⨟ MatrixIso.perm (fun b => Equiv.arrowCongr (.refl (Site b)) e) := by
  rw [Pattern.embed, Plan.readout, Plan.readout, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

end

namespace Growth.StateFamily

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily B X} {a : LimitState B X} {y : StateFamily B Y} {e : ∀ i, X i ≃ Y i}

lemma Represents.tendsto_carry_cost (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e)
    (hy : y.Represents (LimitState.relabel e a)) (C : ℝ) :
    Tendsto (fun i => √(B.weight i) * (dist (Circuit.run (e i) (x i)) (y i) +
      C * √(width ↥(Set.range fun p : X i × X i =>
        e i (p.1+p.2) - e i p.1 - e i p.2)))) B.U (𝓝 0) := by
  have hd := (B.eval_eq_zero_iff.mp (hx.close_run he hy)).sqrt
  have ht := (B.eval_eq_zero_iff.mp he.quasi.thin.eval).sqrt
  have h := hd.add (ht.const_mul C)
  rw [Real.sqrt_zero, mul_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [Real.sqrt_mul (B.nonneg i), Real.sqrt_sq dist_nonneg, Real.sqrt_mul (B.nonneg i),
    mul_add, mul_left_comm C]
  simp [sub_sub, width, StateFamily.run, Set.ncard]

end Growth.StateFamily

open Calibration

variable {p : Plan} (f : SelectedScales p) {E : ∀ i, ThermalSystem (p.sky (f.n i))}
    {A : f.I → StateSpace} {B : f.I → Broadcast}
    (T : ∀ i, Transmission (E i) (p.pattern (f.n i)) (B i) (A i))
    [StateSpace.Facts] [Recenter.Laws]
local notation "mb" => (Growth.ScaledFamily.mk f.scale A)

namespace Growth.StateFamily

lemma Represents.tendsto_record {X Y : f.I → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily mb X} {a : LimitState mb X} {y : StateFamily mb Y} {e : ∀ i, X i ≃ Y i}
    (hx : x.Represents a) (he : (mb).QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a))
    {u : ℝ} (cx : Caps 0 u x) (cy : Caps 0 u y) :
    Tendsto (fun i => dist
      (Circuit.run ((p.pattern (f.n i)).embed (e i)) ((T i).record (x i)))
      ((T i).record (y i))) f.V (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (hx.tendsto_carry_cost he hy (2*u))
  filter_upwards [cx,cy] with i xi yi
  have h := (T i).dist_run_record_le xi yi (e i)
  rw [Real.sqrt_inv, ← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.2 (p.log_K_pos _))).mpr h

end Growth.StateFamily

namespace Swap
open Circuit Growth

lemma bandLamp_record (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, AddCommGroup (Lo n)]
    [∀ n, Alphabet (Hi n)] [∀ n, AddCommGroup (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)
    (he : (mb).QuasiAdditiveEquiv (fun i => e (f.n i)))
    {x : StateFamily mb (fun i => X (f.n i))}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (LimitState.relabel (fun i => e (f.n i))
      (LimitState.pack (LimitState.anchor _ _ 0) (LimitState.anchor _ _ 1)))) :
    Tendsto (fun i => dist ((bandLamp p X Lo Hi e).on p (f.n i) (E i))
      (run (p.readout X (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  have h := StateFamily.Represents.tendsto_record f T
    ((StateFamily.represents_anchor mb _ 0).pack (StateFamily.represents_anchor mb _ 1)) he hx
    ((StateFamily.caps_anchor mb _ le_rfl zero_le_one).pack (StateFamily.caps_anchor mb _ zero_le_one le_rfl))
    cx
  refine h.congr fun i => ?_
  rw [bandLamp_on, dist_run]
  dsimp only [StateFamily.pack, StateFamily.anchor]
  rw [(T i).record_pack (StateSpace.caps_anchor _ le_rfl zero_le_one)
    (StateSpace.caps_anchor _ zero_le_one le_rfl), (T i).record_anchor _ le_rfl,
    (T i).record_anchor _ zero_le_one]

lemma busLamp_record [DigitScale.Facts] (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]
    {x : StateFamily mb (fun i => ComplexDigits (b (f.n i)) α)}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (Register.step mb _ α (fun i => s (f.n i)))) :
    Tendsto (fun i => dist ((busLamp p b s α).on p (f.n i) (E i))
      (run (p.readout (fun n => ComplexDigits (b n) α) (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  -- Use a dummy depth for digit lemmas.
  let M : DigitScale f.I := {
    toScaledFamily := mb
    K := ⟨_, f.K_grows⟩
    two_le i := p.two_le_K _
    weight_eq _ := rfl
    N i := ⌈(p.K (f.n i))^2⌉₊
    deep c := (f.K_grows.eventually (eventually_ge_atTop c)).mono fun i hi =>
      (mul_le_mul_of_nonneg_right hi (p.K_pos (f.n i)).le).trans
        ((sq _).ge.trans (Nat.le_ceil _))
  }
  have split (n) : b n = min (s n) (b n) + (b n - s n) := by omega
  have he := M.qiso_chart (fun i => b (f.n i)) (fun i => min (s (f.n i)) (b (f.n i)))
    (fun i => b (f.n i) - s (f.n i)) (fun i => split (f.n i)) α
  refine bandLamp_record f T _ _ _ (fun n => (ComplexDigits.chart _ _ (split n) α).symm) he.symm cx ?_
  rw [← Register.step_split M α (fun i => split (f.n i)), LimitState.relabel_symm_cancel he,
    Register.step_min]
  exact hx

end Swap
end OAI.NumberTheory.Transcendence.Schanuel
