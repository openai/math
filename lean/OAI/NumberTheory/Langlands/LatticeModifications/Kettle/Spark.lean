module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Guest
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.DigitTest
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
Shallow patches install a constant-polynomial era, including a residual station.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link

/-- Radius for active stickers. -/
structure Spark (l : S.Scope p) where
  t : unitBall l.field.K
  ne : t ≠ 0
  small : ‖t‖ < 1

namespace Spark

open ArithmeticGeometry.Langlands

variable (s : Spark l)
def v := -Real.log ‖s.t‖

def stamp : Signet l (Bool × Unit) where
  t := s.t
  nonzero := s.ne
  small := s.small
  q _ _ := 0
  vanish _ _ := Polynomial.eval_zero
  N _ _ := some 1

lemma pos : 0 < s.v := s.stamp.positive

lemma lock {d : ℝ} (h : s.v ≤ d)
    (z : StringTag p) (hz : ∃ x hx, z = Tag.standard p x hx)
    (hd : z.α - p.val ∈ Tags.integralDepth p _ d) :
    lockAt l.field z s.t 0 (some 1) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have te : WittVector.teichmuller p x ∈ Tags.integralDepth p _ d := by
    simpa [Tag.standard] using (Tags.integralDepth p (Tilt p (Cp p)) d).neg_mem hd
  have hn : ‖x‖ ≤ ‖s.t‖ := by
    rw [← Real.exp_log (norm_pos_iff.mpr s.ne)]
    refine le_trans (Tags.teich_integralDepth.mp te) (Real.exp_le_exp.mpr ?_)
    exact neg_le.mp h
  obtain ⟨y,hy⟩ := unitBall.dvd_iff_norm_le.mpr hn
  exact ⟨y, by simp [Tag.standard, hy, Precision.power]⟩

lemma exists_small (l : S.Scope p) {d : ℝ} (h : 0 < d) :
    ∃ s : Spark l, s.v ≤ d := by
  obtain ⟨u,hu⟩ := exists_pRad_eq p (Real.exp_pos (-d))
  have hp : 0 < u := pRad_lt_pRad.mp (by
    rw [hu, pRad_zero]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))
  obtain ⟨q,hq,hqu⟩ := exists_rat_btwn hp
  have hn : ‖l.field.scale q‖ < 1 := by
    rw [l.field.norm_scale, ← pRad_zero p]
    exact pRad_lt_pRad.mpr hq
  have hl : Real.exp (-d) < ‖l.field.scale q‖ := by
    rw [l.field.norm_scale, ← hu]
    exact pRad_lt_pRad.mpr hqu
  refine ⟨⟨⟨l.field.scale q,hn.le⟩, norm_pos_iff.mp ((Real.exp_pos _).trans hl), hn⟩, ?_⟩
  have a := Real.log_lt_log (Real.exp_pos _) hl
  rw [Real.log_exp] at a
  exact neg_le.mp a.le

variable {ι : Type*} {U : UFrame ι} {y : ℕ → S.QuakeShape}
    {L : Patch l} {d δ : ℝ} {r : Station ι l y} {A : Badges}

lemma fits (h : L.Fit) (hr : r.Valid U A) (a : L.Around d δ r A) (hv : s.v ≤ d) :
    s.stamp.Fits ((a.guard h).tags r.v0) := by
  intro i j
  change lockAt _ (r.v0.tag (L.slot i.1) j) s.t 0 (some 1)
  apply s.lock hv
  · exact hr.standard _ (by rw [a.slots]; exact L.slot_mem _) _
  · cases i.1
    · exact a.shallow _
    · simpa only [Patch.slot, ← a.pair0] using a.shallow j

def diadem (h : L.Fit) (m : ℕ) : Diadem h.rise.twin :=
  ⟨s.stamp,m⟩

lemma active (h : L.Fit) (m : ℕ) :
    (s.diadem h m).A.Active (Scene.residual _ l.field) s.t := by
  refine s.stamp.active _ _ m (fun _ _ => Tag.residual _ _) ?_
  intro i j
  refine ⟨0,?_⟩
  simp [stamp, Tag.residual]

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Spark
