module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Defect
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SmallSpan
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Interchange beyond tight bases
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

/-- Fit both size and support bounds. -/
def Fits (b : VolumeData) (d u : ℝ) (p : PP X) : Prop :=
  p.size ≤ d ∧ b.t + p.portLayout.rad ≤ u

lemma Fits.push {d u : ℝ} {p : PP X} (h : Fits b d u p)
    (M : Matrix Y X ℂ) (e : Surj M) : Fits b d u (p.push M e) :=
  ⟨(p.size_push_le ..).trans h.1,h.2⟩

lemma Fits.mono [Totals] {d u : ℝ} {p q : PP X}
    (hp : Fits b d u p) (hq : Fits b d u q)
    {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    (c : Cost b.t p.portLayout q.portLayout E 0) [DecidableEq X]
    (h : p.Action q 1 E) :
    p.total b ≤ q.total b + 400 * u * d := by
  apply (Totals.mono b c h).trans
  rw [show 400 * u * d = (d+d) * (100 * (u+u)) by ring]
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have := b.tpos
  exact add_le_add le_rfl (mul_le_mul (add_le_add hp.1 hq.1) (by linarith [hp.2,hq.2])
    (by positivity) (add_nonneg (p.size_nonneg.trans hp.1) (q.size_nonneg.trans hq.1)))

lemma views_fit {u d e : ℝ} (p : PP X) (q : PP Y)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :

    Fits b (d*e) u (photo p.gen q.gen) ∧ Fits b (d*e) u (negative p.gen q.gen) := by
  have r : b.t + (p.portLayout.prod q.portLayout).rad ≤ u := by
    have := PortLayout.rad_prod_le p.portLayout q.portLayout
    rcases le_total p.portLayout.rad q.portLayout.rad with h|h
    · rw [max_eq_right h] at this
      linarith [p.portLayout.rad_nonneg]
    · rw [max_eq_left h] at this
      linarith [q.portLayout.rad_nonneg]
  have k := mul_le_mul hp hq q.size_nonneg (p.size_nonneg.trans hp)
  refine ⟨⟨le_trans ?_ k,r⟩,⟨le_trans ?_ k,r⟩⟩
  · simp [photo,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * Fintype.card Y by positivity]
  · simp [negative,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * (Fintype.card q.K + (Fintype.card Y:ℝ)) by positivity]

variable [Totals]

lemma defect_lower (p : PP X) (q : PP Y) :
    -defect b p q ≤ 400 * (b.t + p.portLayout.rad + q.portLayout.rad) * (p.size * q.size) := by
  obtain ⟨hf,hn⟩ := views_fit b p q le_rfl le_rfl le_rfl
  rw [defect_views,neg_sub,sub_le_iff_le_add']
  refine Fits.mono b hf hn (Cost.one ..) ?_
  intro v x h
  rw [one_mulVec,one_mulVec]
  exact photo_implies_negative v x h

@[implicit_reducible] def enlarged (p : PP X) (c : Lift p.gen) : PP c.Z where
  K := p.K
  gen := c.big

lemma defect_lift {u d e : ℝ} (p : PP X) (q : PP Y) (c : Lift p.gen)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hc : (enlarged p c).size ≤ d)
    (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :
    defect b p q ≤ defect b (enlarged p c) q + 800 * u * (d*e) := by
  obtain ⟨hf,hn⟩ := views_fit b p q hp hq hu
  obtain ⟨hf',hn'⟩ := views_fit b (enlarged p c) q hc hq hu
  change Fits _ _ _ (photo c.big q.gen) at hf'
  change Fits _ _ _ (negative c.big q.gen) at hn'
  have pos := Fits.mono b (Fits.push b hf' _ c.surj_spin) hf (Cost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.photo_implies v x h)
  have neg := Fits.mono b hn (Fits.push b hn' _ c.surj_spin) (Cost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.implies_negative v x h)
  rw [Totals.gl] at pos neg
  rw [defect_views,defect_views]
  change _ ≤ (negative c.big q.gen).total b - (photo c.big q.gen).total b + _
  linarith only [pos,neg]

theorem bounds : Bounds 1624 where
  nonneg := by norm_num
  lower b _ _ _ _ p q := by
    apply (defect_lower b p q).trans
    have := b.tpos
    have := p.portLayout.rad_nonneg
    have := q.portLayout.rad_nonneg
    rw [mul_assoc _ p.size q.size]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p.size_nonneg q.size_nonneg)
  upper b _ _ _ _ p q s t d e hp hq := by
    obtain ⟨i,ti,di⟩ := hp.shade.lift
    obtain ⟨j,tj,ej⟩ := hq.shade.lift
    let r := enlarged p i
    let l := enlarged q j
    let u := b.t + p.portLayout.rad + q.portLayout.rad + s + t
    have h : b.t + p.portLayout.rad + q.portLayout.rad ≤ u := by
      unfold u; linarith [hp.err_nonneg,hq.err_nonneg]
    have h' : b.t + q.portLayout.rad + r.portLayout.rad ≤ u := by
      rw [add_right_comm]; exact h
    have hu := (add_nonneg (add_nonneg b.tpos.le p.portLayout.rad_nonneg) q.portLayout.rad_nonneg).trans h
    have A := defect_lift b p q i hp.card hq.card di h
    have B := defect_lift b q r j hq.card di ej h'
    rw [defect_symm b q r, defect_symm b l r] at B
    have C := (tight_estimate b r l ti tj (M := u) le_rfl).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul di ej l.size_nonneg hp.size_nonneg)
        (by positivity))
    change _ ≤ 1624 * u * d * e
    linarith only [A,B,C]

end TensorBound

open TensorBound

theorem HasInterchange.of_estimates [Totals] : HasInterchange where
  bounds := ⟨_,TensorBound.bounds⟩
  exact_left b _ _ _ _ g q := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    exact defect_zero ..
  exact_right b _ _ _ _ p g := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    rw [defect_symm]
    exact defect_zero ..
