module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Scales
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-! Payment for the word shear formed in a lens crossing. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

theorem step_time (K : Sky) (p : Nat.Primes) (k : K.G) (z : K.Z) (j : ℤ) :
    (step K p k z j).1.toAdd = Packet.shift z.1.toAdd p j := by
  simp [step, Packet.shift, logPrime]

def Seed.weight (P : Seed) (p : Nat.Primes) := ‖P.sig.rho p 1‖ ^ 2

lemma Seed.weight_le (P : Seed) (p : Nat.Primes) (hp : p ∈ P.sig.good) :
    |P.weight p| ≤ 1 := by
  rw [Seed.weight, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (P.valid.sigValid.bound p hp _)

namespace Station

variable {e : Station P}

/-- Address timestamp at a location. -/
lemma Fit.mesh (h : e.Fit) {z : e.g.K.Z} (hz : Packet.ok e.m z.1.toAdd) :
    Packet.mesh e.m z.1.toAdd (e.stamp (e.g.C.tag z)) :=
  ⟨hz, h.stamp z hz⟩

namespace Healthy

variable (h : e.Healthy) {L H : Box}
include h

lemma ok_low (hL : e.Low L) {x} (hx : x ∈ L.band.region) : Packet.ok e.m x := by
  change |x| ≤ e.M ^ 79
  rw [abs_le]
  exact ⟨((neg_le_neg (h.large.pow_mono (by decide))).trans hL.left).trans hx.1.le,
    (hx.2.trans hL.right).trans ((neg_nonpos.mpr (pow_nonneg h.large.pos.le _)).trans
      (pow_nonneg h.large.pos.le _))⟩

lemma ok_high (hH : e.High H) {x} (hx : x ∈ H.band.region) : Packet.ok e.m x := by
  have g : 0 ≤ x :=
    ((pow_nonneg h.large.pos.le _).trans hH.left).trans hx.1.le
  rw [Packet.ok, abs_of_nonneg g]
  exact (hx.2.trans hH.right).trans (h.large.pow_mono (by decide))

lemma norm_fac (b : Ori) {x y} (hxy : Packet.mesh e.m x y) :
    ‖(P.fac e.m b x y : ℂ)‖ ≤ 1 + |P.η e.m| := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.ready.fac_pos ..)]
  linarith only [(abs_le.mp (h.ready.fac_mesh b hxy)).2, le_abs_self (P.η e.m)]

variable {w : Crossing e.g}

lemma crossing (hL : e.Low L) (hH : e.High H) (hw : Crossing.OK P.sig.good L H w) :
    ∃ c, P.Coeff e.m 1 c ∧ ‖P.σ c‖ ^ 2 ≤ e.θ * P.weight w.p ∧
      e.row .low w.low ⬝ᵥ e.row .high w.high = P.red e.m c := by
  obtain ⟨z,k,u⟩ := hw.shift
  rw [show z * e.g.K.disp w.p 1 k = step e.g.K w.p k z 1 by simp [step]] at u
  obtain ⟨hx,hy,hl,hh⟩ := u
  have mx := h.mesh (h.ok_low hL hx)
  have my := h.mesh (h.ok_high hH hy)
  obtain ⟨φ, hφ, act⟩ := h.code hw.mem z k mx.1
  have step_eq := act 1 my.1
  rw [step_time] at my
  obtain ⟨c,hc,σ,dot⟩ := h.ready.first hw.mem _ _ _ mx my
  refine ⟨c,hc,?_,?_⟩
  · rw [σ, norm_mul, norm_mul, mul_pow, Seed.weight]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [θ, show 4=2*2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [sq]
      exact mul_le_mul (h.norm_fac .low mx) (h.norm_fac .high my)
        (norm_nonneg _) (by positivity)) 2
  · rw [← hl, ← hh, row, row, step_eq]
    exact dot _ _ hφ

/-- Lens payment for receiver at cooling time `s` (pre-translation). -/
theorem shear (hL : e.Low L) (hH : e.High H) (hw : Crossing.OK P.sig.good L H w)
    {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.log e.k) (hs : 0 ≤ s)
    {j : ℕ} (hj : j = 1 ∨ j = 2) :
    shearFee e.c (-(e.row .low w.low ⬝ᵥ e.row .high w.high))
        (e.scalar 0 (-a)) (e.cooled j s)
      ≤ e.tailFee s + e.chunk a s * P.weight w.p := by
  obtain ⟨c,hc,σ,dot⟩ := h.crossing hL hH hw
  rw [dot]
  have hz : ‖-P.σ c‖ ≤ 3 := by
    rw [norm_neg]
    apply le_of_sq_le_sq _ (by norm_num)
    have g := mul_le_mul_of_nonneg_left (abs_le.mp (P.weight_le w.p hw.mem)).2 e.θ_nn
    linarith only [σ,g,h.θ_le]
  have arrow : e.palette.Arrow 0 j (-P.σ c) (fun x => -P.red e.m c * x) := by
    simp only [neg_mul]
    exact .neg (.mul (by omega) (e.coeff_one h.large hc))
  have fee := h.fee.pulse h.physical (Noise.level_zero _) (h.level _ (by omega)) arrow hz ha ha' hs
  apply (mul_le_mul_of_nonneg_left fee (sq_nonneg (temp e.W))).trans
  rw [← mul_assoc, h.temp_sq_speed, one_mul, norm_neg, h.β_eq, tailFee]
  rw [add_comm]
  gcongr
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left σ
    (Real.exp_pos _).le) (by norm_num))
  rw [chunk, goal, mul_add, Real.exp_add]
  exact le_of_eq (by ring)

end Healthy
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
