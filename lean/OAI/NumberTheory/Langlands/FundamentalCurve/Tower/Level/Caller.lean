module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Invoice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Weigh
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc.Jingle

/-!
# Call for comparison
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections HeckeLFunctions Align ED Pairing Forms
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
open scoped BenchKit
variable [ContinuousConstSMul L.ground.Z L.ground.Pt]
variable {f : L.Z} {p : C_c(L.CompactPt, ℝ)}
variable (R : Reservation w f p)

namespace Caller

def bid (l : ℝ) {δ : ℝ} (d : 0 < δ) (a c : w.Disc) : Quote (L := L) w where
  r := ⟨f,fun g => R.off (w.subset g),fun b => R.note (w.ink b),R.fits,R.val⟩
  p := l • p - δ • p
  q := -(l • p) - δ • p
  fits := by
    let M := CcOn (w.C : Set L.ground.Pt)
    have h : p ∈ M := R.paidFits
    have t : L.ground.turn f p ∈ M := R.turnFits
    rintro x (rfl|rfl|rfl|last)
    · exact M.sub_mem (M.smul_mem l h) (M.smul_mem δ h)
    · exact M.sub_mem (M.neg_mem (M.smul_mem l h)) (M.smul_mem δ h)
    · rw [map_sub,map_smul,map_smul]
      exact M.sub_mem (M.smul_mem l t) (M.smul_mem δ t)
    · rw [Set.mem_singleton_iff] at last
      rw [last,map_sub,map_neg,map_smul,map_smul]
      exact M.sub_mem (M.neg_mem (M.smul_mem l t)) (M.smul_mem δ t)
  α := δ • R.key
  gap := ⟨R.gap.left, (CcOn _).smul_mem δ (show R.key ∈ CcOn (w.C : Set L.ground.Pt) from R.gap.right),
    fun x hx => mul_pos d (R.gap.lt x hx)⟩
  lo := a
  hi := c

lemma quoted (a b c : w.Disc) (l : ℝ) {δ ε : ℝ} (d : 0 < δ) (de : δ ≤ ε)
    (h : b.cc ≤ a.cc + δ • R.reserve.cc)
    (j : c.cc ≤ b.cc + δ • R.reserve.cc) :
    let Q := bid R l d a c
    R.due b l - ε • R.error ≤ Q.plus + Q.add ∧
    -(R.due b l) - ε • R.error ≤ Q.minus + Q.sub := by
  have : IsOrderedModule ℝ w.Bill := Permission.instIsOrderedModuleRealDvs w.perm L.ground.Pt
  have res := Reservation.both_bills (A := w.Bill)
    (w.unary 0) (w.unary 1) (L.ground.turn f) (w.perm.graph _ PairIdx.two) R.note
    p R.key (w.ink a) (w.ink b) (w.ink c) (w.ink R.reserve) l de
    w.graph_mono ((w.unary_mono 1).comp R.mono)
    h j
  exact res R.error_nonneg

end Caller

variable [L.BenchKit] [L.Running] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {m : Metering (L.groundKit H)}
variable [Pattern.CylRules L.ground.K]

local notation "K" => (L.groundKit H)

/-- Call for comparison around a disc. -/
public lemma call (pay : Weigh w m) (b : w.Disc) (l : ℝ) (z zf : (K).T 2)
    (pos : ∀ x ∈ b.face.carrier, 0 < R.reserve.cc x)
    (g : ∀ a c, Disc.Inside a b → Disc.Inside b c →
      ∀ δ : ℝ, 0 < δ → Mission m w.S a.face c.face
        (l • p - δ • p : C_c(L.CompactPt, ℝ))
        (-(l • p) - δ • p : C_c(L.CompactPt, ℝ)) f z zf δ) :
    Aligns (yDock H w).o (yDock H w).test ((K).full ((K).ord 2)) m w.support R.error
      (z - zf) (R.due b l) := by
  refine ⟨R.error_nonneg,R.pocket_error,fun ε e => ?_⟩
  obtain ⟨δ,d,de,budget⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 10 * (f.scale + 1) * δ < ε := by
    have h : 0 < 10 * (f.scale + 1) := by have := f.scale_pos; positivity
    obtain ⟨δ,d,hδ⟩ := exists_between (lt_min e (div_pos e h))
    exact ⟨_, d, (lt_min_iff.mp hδ).1.le, (lt_div_iff₀' h).mp (lt_min_iff.mp hδ).2⟩
  obtain ⟨lo,hi,Lb,bU,h,j⟩ := b.fit_pair R.reserve pos d
  obtain ⟨a,La,ab⟩ := Lb.middle
  obtain ⟨c,bc,cU⟩ := bU.middle
  have q := Caller.quoted R lo b hi l d de h j
  exact pay (Caller.bid R l d lo hi) a c La cU z zf δ d.le
    (g a c ab bc δ d) (R.due b l) (ε • R.error) ε
    (R.pocket_due b l) (w.pocket.smul_mem ε R.pocket_error) q.1 q.2 budget

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
