module

public import OAI.NumberTheory.Langlands.Panel.Session.Circuit.Domestic
public import OAI.NumberTheory.Langlands.Register
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Polarity frame argument

One low frame, high trials indexed by options. The low frame sum graded
by target has nonnegative pairing against each trial by twisting addresses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel.Session.Circuit

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} {S : Session U Ω} (w : S.Circuit)

/-- A geometric experiment along a circuit. -/
structure Pool (ι : Type) where
  gate : ∀ i, w.Hi i → Equiv.Perm (Ω i)
  F : S.Flag
  N : S.Flag
  L : S.Flag
  J : S.Flag
  addr : S.Flag
  addrNeg : S.Flag
  x : ι → S.Flag
  y : S.Layouts w.Edge → S.Flag

namespace Pool

open Geometry.Langlands

variable {w} {ι : Type} [Fintype ι] (p : w.Pool ι)

structure Ok : Prop where
  ends : FlagEnds p.F p.N p.L p.J
  neg : S.SplitScore w.target p.N
  address : ConeOpposite p.addr p.addrNeg
  split_addr : S.SplitScore w.target p.addr
  split_addrNeg : S.SplitScore w.target p.addrNeg
  domestic (i) : w.Domestic p.gate (p.x i)
  transverse (i) : ConeTransverse p.addr p.addrNeg (p.x i)
  low : FrameBound (frameSum p.x) p.N (pairing p.L p.L)
  twist {M} (hm : w.Option M) :
    coneAdd (coneAdd p.addr (w.twist p.gate M p.addr)) p.addrNeg = p.y M

structure Frame (ms : ι → S.Layouts w.Edge) : Prop where
  option (i) : w.Option (ms i)
  support : FrameSupport (fun i => p.y (ms i)) p.J
  high : FrameBound (frameSum (fun i => p.y (ms i))) p.F (pairing p.J p.J)

def low : S.Flag := w.grade (frameSum p.x)

variable {p}

theorem Ok.low_bound (h : p.Ok) :
    FrameBound p.low p.N (pairing p.L p.L) := by
  have hb := h.low.map w.sound.contraction (w.sound.norm _)
  simpa only [w.fixed h.neg] using! hb

theorem Ok.cross (h : p.Ok) {M} (hm : w.Option M) : 0 ≤ pairing (p.y M) p.low := by
  have ha : ConeTransverse p.addr p.addrNeg p.low := by
    have hf := w.fixed h.split_addr
    have hn := w.fixed h.split_addrNeg
    simpa only [hf, hn] using! (w.sound.contraction.map_transverse
      (frameSum_transverse h.address h.transverse) (by rw [hf, hn]))
  have ht : w.twist p.gate M p.low = p.low :=
    hm.fixed _ (frameSum_mem (w.cone p.gate) (w.closed _) h.domestic)
  rw [← h.twist hm]
  apply le_trans _ (pairing_coneAdd_ge ..)
  rw [pairing_comm p.addrNeg,ha.right,add_zero]
  apply le_trans _ (pairing_coneAdd_ge ..)
  have hx := (hm.twist p.gate).pair p.addr p.low
  rw [ht,pairing_comm p.addr,ha.left] at hx
  rw [hx,pairing_comm p.addr,ha.left,add_zero]

variable {ms : ι → S.Layouts w.Edge}

theorem Ok.recovery (h : p.Ok) (f : p.Frame ms) :
    FrameRecovery p.low (frameSum (fun i => p.y (ms i))) p.F p.N
      (pairing p.L p.L) (pairing p.J p.J) :=
  h.ends.recovery h.low_bound f.high (by
    rw [pairing_comm]
    exact frameSum_nonneg (fun i => h.cross (f.option i)))

/-- A point pairing suitably with the positive frame, and whose shift by L
pairs suitably with a test, has to pair suitably with that test too. -/
theorem Ok.test (h : p.Ok) (f : p.Frame ms) {z : S.Flag} {M} (hm : w.Option M)
    (hz : 0 ≤ pairing z p.L + pairing z p.N)
    (hf : ∀ i, 0 ≤ pairing (p.y (ms i)) z)
    (ht : 0 ≤ pairing (coneAdd z p.L) (p.y M)) :
    0 ≤ pairing z (p.y M) := by
  have r := h.recovery f
  have o := h.ends.bridge r (r.symm.opposite f.support le_rfl)
  have par := r.parallel_low o (frameSum_nonneg hf) hz
  rw [← par.symm.cancel]
  apply le_trans _ (pairing_coneAdd_ge ..)
  exact add_nonneg ht (by rw [pairing_comm]; exact h.cross hm)

theorem Ok.single [Unique ι] (h : p.Ok) {M : S.Layouts w.Edge}
    (f : p.Frame (fun _ => M)) :
    coneAdd (p.y M) p.N = p.low := by
  have q : frameSum (fun _ : ι => p.y M) = p.y M := by
    have he := frameSum_pairing_eq (fun _ : ι => p.y M)
    have hl := frameSum_pairing_le (fun _ : ι => p.y M) (p.y M)
    rw [Fintype.sum_unique] at he hl
    rw [pairing_comm] at he
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    simp only [pairing] at he hl
    simp only [dist_self] at he hl
    linarith
  simpa only [q] using (h.recovery f).symm.add

end Pool
end OAI.NumberTheory.Langlands.Panel.Session.Circuit
