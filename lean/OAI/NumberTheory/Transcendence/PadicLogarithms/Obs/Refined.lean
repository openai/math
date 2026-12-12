module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Deform
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Un-rounded price bound

Opening up the estimates of Chord, Packet, Deform (traces
the last part of each proof). Rail size and state size
themselves in place of the format budgets. For reuse in P2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Real Tensor Dual Format

variable {f : Format}

namespace Chord

variable (c : Chord f)

def bill := bits c.S + (2 * bits c.A + 5) * f.gap

lemma budget' :
    c.fee 0 src + c.fee (Fin.last _) dst + f.n * c.rate ≤ c.bill := by
  unfold fee rate
  rw [f.src_chord, f.dst_chord]
  calc
    _ ≤ bits c.S + (2*f.gap + 4*f.tol)*bits c.A + f.n*f.tol := by
      have h := mul_le_mul_of_nonneg_right (f.src_rail 0) (bits_nonneg c.A)
      have g := mul_le_mul_of_nonneg_right f.dst_last (bits_nonneg c.A)
      rw [f.x₀] at h
      rw [f.x_last] at g
      rw [f.x₀, f.x_last, bits_prod]
      linarith only [h, g]
    _ ≤ c.bill := by
      unfold bill
      linarith only [mul_le_mul_of_nonneg_right f.stations_le f.tol_pos.le, f.u_mul_tol,
        mul_le_mul_of_nonneg_right c.bits_A f.tol_pos.le, f.tol_le_gap,
        f.gap_pos]

theorem tp' (big : f.Big) (d : c.Data ℂ) : TP f.layout d.out c.bill := by
  have hx : c.cover.At src (fun x => x.1.1) := fun _ _ h => h.1.1 rfl
  have hy : c.cover.At dst (fun x => x.1.2.1) := fun _ _ h => h.1.2.1 rfl
  have gate (j) : TP c.cover
      (fun x => d.gate j (x.1.2.2 j) (x.2 j.succ) (x.2 j.castSucc)) c.rate :=
    (c.seam_tp big d j).pull (M := c.cover)
      (f := fun x => (x.1.2.2 j, x.2 j.succ, x.2 j.castSucc))
      (fun _ _ _ h => ⟨h.1.2.2 j, h.2 j.succ, h.2 j.castSucc⟩)
  have hlo := ((c.pay 0 src).prod hx.band).tp (fun v => d.L v.1 v.2)
  have hhi := (hy.band.prod (c.pay (Fin.last _) dst)).tp (fun v => d.R' v.1 v.2)
  refine ((hlo.mul hhi).mul
    (TP.prod (s := Finset.univ) (fun j _ => gate j))).contract.mono ?_
  simpa only [add_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using c.budget'

namespace Data

variable {c}

open MvPolynomial in
theorem mem_packet' (big : f.Big) (d : c.Data ℂ) :
    d.out ∈ packet f.layout (f.u ^ 3) c.bill := by
  have samples (m : ℂ → qbar) (hm : ∀ a, IsOfFinOrder (m a)) :
      Atom (TP f.layout) (f.u ^ 3) c.bill (eval m ∘ (d.params X).out) := by
    rw [params_map, show eval m ∘ X = m by funext; simp]
    have h := d.params_atom big hm
    refine ⟨h.integral, h.house, fun σ => ?_⟩
    rw [params_map]
    exact c.tp' big _
  have h := mem_packet_of_grid _ samples id
  rw [params_map, show eval₂Hom qbar.val.toRingHom id ∘ X = id by funext; simp] at h
  exact h

end Data
end Chord

namespace Box

variable {b : Box f}

namespace Script

variable (d : b.Script)

open Filter Topology in
lemma exec_packet' (big : f.Big) :
    d.exec ∈ packet f.layout (f.u ^ 3) b.path.bill := by
  rw [d.zero]
  refine (isClosed_packet ..).mem_of_tendsto
    ((d.continuous_curve.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [d.curve_twist hq]
  exact (d.twist q).mem_packet' big

end Script

open Script in
theorem chain_packet (big : f.Big)
    (L : Matrix b.State f.End ℂ) (R : Matrix f.End b.State ℂ)
    (B : Fin f.n → Bit → Fin b.a → Matrix (Fin b.h) (Fin b.h) ℂ)
    (E : Fin f.n → Bit → Matrix b.State b.State ℂ)
    (hE : ∀ j z, ((E j z).rank : ℝ) ≤ b.a * b.i * b.h / f.u ^ 500) :
    chain L R (fun j z => block b (B j z) + E j z) ∈
      packet f.layout (f.u ^ 3) b.path.bill := by
  choose v w hw using fun j z =>
    (MatrixApprox.rank_le_iff_factor (p := Fin b.r) (E j z)).mp (by
      rw [Fintype.card_fin]
      exact Nat.le_floor (hE j z))
  let d : b.Script :=
    { L := L
      R := R
      B := B
      V := fun j k z y => if k.1 = z then v j k.1 y k.2 else 0
      W := fun j k x => w j k.1 k.2 x }
  have hg (j z) : Matrix.of (d.gate j z) = block b (B j z) + E j z := by
    rw [← hw]
    ext y x
    simp [gate, d, Matrix.mul_apply]
    change (∑ k : Bit × Fin b.r, if k.1 = z then v j k.1 y k.2 * w j k.1 k.2 x else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hh := d.exec_packet' big
  simp only [exec, hg] at hh
  exact hh

lemma bill_le (b : Box f) {R S : ℝ}
    (size : logb 2 (b.a * b.i * b.h : ℝ) ≤ S + 1 / f.u ^ 500)
    (saving : 500 * logb 2 f.u ≤ R - logb 2 b.a - 2 * logb 2 b.h) :
    b.path.bill ≤ S + (R-10) * f.gap := by
  have state : bits b.path.S ≤ S + f.tol := by
    have := b.active
    have := b.inactive
    have := b.spin
    have := f.pos
    rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)] at size
    have he : 1 / f.u ^ 500 ≤ f.tol/2 := by
      unfold Format.tol
      field_simp
      exact f.two_le.trans (le_self_pow₀ f.one (by decide))
    change bits ((Fin b.slopes × Fin b.i) × Fin b.range × Fin b.h) ≤ _
    rw [bits_prod, bits_prod, bits_prod]
    simp only [bits, Nat.card_fin]
    linarith only [size, b.log_pad, he]
  have rail : 32 ≤ R - 2 * bits b.path.A := by
    have hu : 1 ≤ logb 2 f.u := by
      simpa using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) f.two_le
    change _ ≤ R - 2 * bits (Fin b.range × Fin b.h)
    rw [bits_prod]
    simp only [bits, Nat.card_fin]
    linarith only [b.log_pad, b.log_slopes, saving, hu, f.tol_le]
  unfold Chord.bill
  linarith only [state, mul_le_mul_of_nonneg_right rail f.gap_pos.le, f.tol_le_gap, f.gap_pos]

end Box

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
