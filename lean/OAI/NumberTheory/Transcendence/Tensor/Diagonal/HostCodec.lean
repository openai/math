module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Host codec bounds

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

open Codec

set_option exponentiation.threshold 6000

variable (s : Scale) {w : ℕ}

theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]

theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega

theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]

theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])

theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono (by diag_bound s [h])

theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by diag_bound s)

theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by simp only [Nat.card_fin]; diag_bound s)

theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by diag_bound s)

theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
