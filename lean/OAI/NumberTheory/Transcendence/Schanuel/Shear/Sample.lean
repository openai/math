module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
# The single-sample bound for a shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear

open Tensor Presentation Circuit GHZ Filter Topology
open scoped Classical

/-- Single-sample estimate. -/
def SampleBound : Prop :=
  ∀ (r : Tune) {v : Tensor.Flat.Profile}, v.Tight → PeriodRelations.Score.Conic v →
  ∀ (p : Places.Sample v r.t) (c : ℂ), ‖c‖ ≤ Real.exp (-r.a*r.k) →
  (r.shearPacket c (Real.exp (-r.s / r.t))).vol ⟨_, p.P, r.side⟩ ≤ 15*r.tail

private lemma packet_vol_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    [Nonempty X] (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) (b : VolumeData) :
    (letI := F; letI := d; (packet net y B).vol b) =
      (letI := F'; letI := d'; (packet net y B).vol b) := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  rfl

private lemma inverse_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    (A B C : Matrix X X ℂ)
    (h : letI := F; letI := d; A * B = 1)
    (k : letI := F'; letI := d'; C * A = 1) :
    B = C := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  let := F
  let := d
  exact (left_inv_eq_right_inv k h).symm

lemma vol_pulse_pair {X Y : Type}
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y z : ℝ) (b : VolumeData) :
    (Gen.pulse ((Layout.atom y X).prod (Layout.atom z Y))).vol b = 0 := by
  rw [← Gen.pulse_prod, ← Gen.wire_pulse, ← Gen.wire_pulse, Gen.vol_prod,
    Gen.vol_wire, Gen.vol_wire, add_zero]

variable {ι : Type} {W : Env ι}

namespace Lantern

variable (P : Pattern W.thermalScale)

abbrev post : ThermalReg W.thermalScale := P.block Quart ◇ P.block Bit
abbrev n (i : ι) : ℕ := 2 ^ P.bits i

def wave (r : OffDiagonal) (i : ι) (c : ℂ) :
    Matrix (post P i) (post P i) ℂ := r.wave (n P i) c

lemma wave_back (r : OffDiagonal) (g : post P ⇝ post P) (i : ι) (c : ℂ)
    (h : g.mat i = wave P r i c) :
    (invG g).mat i = wave P r i (-c) := by
  rw [MatrixIso.mat_invG]
  have hf := g.forward i
  rw [h] at hf
  have hk : r.wave (n P i) (-c) * r.wave (n P i) c = 1 := by
    rw [OffDiagonal.wave_mul, neg_add_cancel, OffDiagonal.wave_zero]
  exact inverse_inst _ _ _ _ _ _ _ hf hk

def y (u : ℝ) (i : ι) := P.k * u * W.eps i

def shore (u v : ℝ) (i : ι) : Layout ℝ (post P i) :=
  (Layout.atom (y P u i) (P.block Quart i)).prod (.atom (y P v i) (P.block Bit i))

lemma gap (te : W.t = W.eps) {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (i : ι) :
    |y P u i - y P v i| ≤ 4*P.k*W.t i := by
  have := P.pos
  have := W.eps_pos i
  rw [y,y,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos P.pos, abs_of_pos (W.eps_pos i), te, mul_comm P.k]
  gcongr
  exact (abs_sub _ _).trans (by linarith)

lemma good (te : W.t = W.eps) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ i in W.U, Good P.k a (W.t i) (n P i) := by
  apply eventually_good P.one_lt ha W.t_pos (fun _ => Nat.cast_nonneg _) W.t_zero
  rw [te]
  simp only [n, Nat.cast_pow, Nat.cast_ofNat]
  exact P.law

variable [Sound] [HasCellAction] (T : System W)

def beam (u v : ℝ) : Cell W (post P) :=
  T.ghz (P.block Quart) (P.k*u) (P.k*u) ⊠ T.ghz (P.block Bit) (P.k*v) (P.k*v)

private lemma ghz_pulse {X : ThermalReg W.thermalScale} (hX : X.Warm) (a : ℝ) :
    (T.ghz X a a).Play (fun i => Gen.pulse (.atom (a * W.eps i) (X i))) := by
  simp_rw [← Gen.wire_pulse]
  exact ⟨(Rep.wire W X _ (mildPos W a)).rad, (T.val_wire hX a).symm⟩

variable [HasInterchange]

lemma play (u v : ℝ) :
    (beam P T u v).Play (fun i => Gen.pulse (shore P u v i)) := by
  rw [beam, Cell.pack_eq_tensor]
  exact (ghz_pulse T (P.warm_block Quart) (P.k*u)).prod_pulse
    (ghz_pulse T (P.warm_block Bit) (P.k*v))

lemma bound (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    {c : ℂ} (hc : ‖c‖ ≤ Real.exp (-a*P.k))
    (g : post P ⇝ post P) (hg : ∀ i, g.mat i = wave P r i c)
    (s : ℝ) (hs : 0 ≤ s) :
    ShiftedLattice.call (beam P T u v) (run g (beam P T u v)) s ≤
      15 * (span P.k a * Real.exp (-s / (8*span P.k a))) := by
  apply packet_call (play P T u v) (mildPos W (P.k*u))
  obtain ⟨prof,ht,hcon,hp⟩ := T.sampled
  filter_upwards [good P te ha] with i hi
  have hpulse : (Gen.pulse (shore P u v i)).vol (W.bell i) = 0 :=
    vol_pulse_pair (X := P.block Quart i) (Y := P.block Bit i) _ _ _
  rw [hpulse, sub_zero, hg]
  obtain ⟨p,pe⟩ := hp i
  let r' : Tune := {
    toOffDiagonal := r, n := n P i, k := P.k, a := a, t := W.t i, s := s
    y := y P u i, z := y P v i, side := W.side i
    good := hi, strike := hs, gap := gap P te hu hv i
  }
  have hv' : (r'.shearPacket c (Real.exp (-s / W.t i))).vol (W.bell i) ≤ 15*r'.tail := by
    rw [Env.bell, ← pe]
    exact lum r' ht hcon p c hc
  exact le_trans (le_of_eq (packet_vol_inst _ _ _ _ _ _ _ _)) hv'

/-- The thermal two-wire bound, in the cell model. -/
lemma flame (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    (g : post P ⇝ post P) (hg : ∀ i, g.mat i = wave P r i (Real.exp (-a*P.k))) :
    dist (run g (beam P T u v)) (beam P T u v) * arc P.k ≤
      ThermalSystem.peak * Real.exp (-a / ThermalSystem.peak) := by
  apply le_trans _ (span_pay P.one_lt ha)
  apply mul_le_mul_of_nonneg_right _ (arc_pos P.one_lt).le
  have hc : ‖(Real.exp (-a*P.k) : ℂ)‖ ≤ Real.exp (-a*P.k) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact dist_bound _ _ (span_pos P.one_lt a)
    (bound P T lum te r hu hv ha hc g hg)
    (bound P T lum te r hu hv ha (by rw [norm_neg]; exact hc) (invG g)
      (fun i => wave_back P r g i _ (hg i)))

end Lantern

end OAI.NumberTheory.Transcendence.Schanuel.Shear
