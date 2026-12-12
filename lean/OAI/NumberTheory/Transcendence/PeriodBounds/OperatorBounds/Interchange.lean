module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Complementarity
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DefectBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Interchange
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.SectorBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts

/-!
# Freezing the interchange

Adapts Schanuel.Presentation.Defect, Schanuel.Presentation.Interchange
(semi-mechanical port including close copies). See also source
directories for credits.
-/

@[expose] public noncomputable section

open Matrix hiding vec
open scoped Classical

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice

variable [HasFullValueGroup]
namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : ValuedVolumeData)

variable (p : PP X) (q : PP Y)

lemma defect_formulaₚ :
    defectₚ b p q =
      Fintype.card q.K * p.gen.totalₚ b + Fintype.card p.K * q.gen.totalₚ b -
      (p.prod q).cond.totalₚ b +
      Fintype.card Y * p.cond.totalₚ b + Fintype.card X * q.cond.totalₚ b := by
  have e : (p.prod q).gen.totalₚ b = (p.gen.prod q.gen).totalₚ b :=
    Gen.total_reindexₚ _ _ (PP.zip ..)
  rw [defectₚ,netₚ,e,Gen.total_prodₚ,netₚ,netₚ]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

lemma photo_gen_totalₚ :
    (photo p.gen q.gen).gen.totalₚ b = (p.prod q).cond.totalₚ b := by
  rw [gen_photo,Gen.total_reindexₚ]

lemma defect_viewsₚ :
    defectₚ b p q = (negative p.gen q.gen).totalₚ b - (photo p.gen q.gen).totalₚ b := by
  have e : (negative p.gen q.gen).gen.totalₚ b = (p.cond.prod q.gen).totalₚ b :=
    Gen.total_reindexₚ _ _ (Equiv.prodSumDistrib ..).symm
  rw [defect_formulaₚ,PP.totalₚ,PP.totalₚ,e,photo_gen_totalₚ,cond_photo,cond_negative,
    show front p.gen = p.cond from rfl, show front q.gen = q.cond from rfl,
    Gen.total_prodₚ,Gen.total_prodₚ,Gen.total_prodₚ]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

/-- When there is nothing to condition in p both views have no output. -/
lemma defect_zeroₚ [ValuedVolumeLaws] [IsEmpty p.K] : defectₚ b p q = 0 := by
  rw [defect_viewsₚ,ValuedVolumeLaws.empty,ValuedVolumeLaws.empty,sub_self]

lemma cond_swapₚ : (p.prod q).cond.totalₚ b = (q.prod p).cond.totalₚ b := by
  let f : ((p.K ⊕ X) × q.K ⊕ p.K × Y) ≃ (q.prod p).K :=
    Equiv.sumCongr (Equiv.prodComm ..) (Equiv.prodComm ..)
  rw [← photo_gen_totalₚ, ← Gen.total_reindexₚ (q.prod p).cond b f]
  symm
  apply Gen.Injection.totalₚ
  refine ⟨Equiv.prodComm ..,fun _ _ _ r => ⟨r.2,r.1⟩,(Equiv.prodComm ..).injective,?_,
    fun _ i h => (h ((Equiv.prodComm ..).surjective i)).elim⟩
  rintro (⟨_,_⟩|⟨_,_⟩) i <;> exact mul_comm ..

lemma defect_symmₚ : defectₚ b p q = defectₚ b q p := by
  rw [defect_formulaₚ,defect_formulaₚ,cond_swapₚ]
  ring

abbrev ValuedDualFrame.foil {m : PortLayout} {a : ℝ} (t : ValuedDualFrame m (X ⊕ Y) a) : Gen Y :=
  Cross.trail t.flip.gen

lemma foil_nearₚ {a M : ℝ} {m : PortLayout}
    (t : ValuedDualFrame m (p.K ⊕ X) a) (ep : p.gen = t.gen)
    (hM : a + p.portLayout.rad ≤ M) :
    |netₚ b p + t.foil.totalₚ b.flip| ≤ p.size * (8 * M) := by
  have hM' : a + m.rad ≤ M := by
    change a + p.gen.portLayout.rad ≤ M at hM
    rw [ep] at hM
    exact hM
  calc
    _ = |p.gen.totalₚ b - ((Cross.led p.gen).totalₚ b - t.foil.totalₚ b.flip)| :=
      congrArg _ (sub_sub_eq_add_sub _ _ _ |>.trans (add_sub_right_comm ..)).symm
    _ ≤ _ := by
      rw [ep]
      apply (abs_sub ..).trans
      apply (add_le_add (t.total_near b) (t.complements b)).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ p.size_nonneg
      linarith

lemma tight_estimateₚ {s t M : ℝ} (tp : p.gen.Twined s) (tq : q.gen.Twined t)
    (hh : b.t + p.portLayout.rad + q.portLayout.rad + s + t ≤ M) :
    defectₚ b p q ≤ 24 * M * (p.size * q.size) := by
  obtain ⟨m,tp,ep⟩ := tp
  obtain ⟨n,tq,eq⟩ := tq
  have := b.tpos
  have hp := tp.nonneg
  have hq := tq.nonneg
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have hM : 0 ≤ M := by linarith [b.tpos]
  let tu := (tp.prod tq).reindex (PP.zip ..)
  have foil_prod : tu.foil = tp.foil.prod tq.foil := rfl
  have eu : (p.prod q).gen = tu.gen := by
    change (p.gen.prod q.gen).rows _ (PP.zip ..).injective = _
    rw [ep,eq]; rfl
  have r : (p.prod q).portLayout.rad ≤ p.portLayout.rad + q.portLayout.rad :=
    (PortLayout.rad_prod_le ..).trans (max_le (by linarith) (by linarith))

  have A := (abs_le.mp (foil_nearₚ b _ tp ep (M := M) (by linarith))).1
  have B := (abs_le.mp (foil_nearₚ b _ tq eq (M := M) (by linarith))).1
  have C := (abs_le.mp (foil_nearₚ b (p.prod q) tu eu (M := M) (by linarith))).2
  rw [foil_prod,Gen.total_prodₚ,PP.size_prod] at C
  rw [defectₚ]
  linarith only [C, mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (Fintype.card Y)),
    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (Fintype.card X)),
    mul_le_mul_of_nonneg_right q.dim_le_size (mul_nonneg p.size_nonneg hM),
    mul_le_mul_of_nonneg_right p.dim_le_size (mul_nonneg q.size_nonneg hM)]

/-- Fit both size and support bounds. -/
def Fitsₚ (b : ValuedVolumeData) (d u : ℝ) (p : PP X) : Prop :=
  p.size ≤ d ∧ b.t + p.portLayout.rad ≤ u

lemma Fitsₚ.push {d u : ℝ} {p : PP X} (h : Fitsₚ b d u p)
    (M : Matrix Y X ℂ) (e : Surj M) : Fitsₚ b d u (p.push M e) :=
  ⟨(p.size_push_le ..).trans h.1,h.2⟩

lemma Fitsₚ.mono [ValuedVolumeLaws] {d u : ℝ} {p q : PP X}
    (hp : Fitsₚ b d u p) (hq : Fitsₚ b d u q)
    {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    (c : ValuedColumnCost b.t p.portLayout q.portLayout E 0) [DecidableEq X]
    (h : p.Action q 1 E) :
    p.totalₚ b ≤ q.totalₚ b + 400 * u * d := by
  apply (ValuedVolumeLaws.mono b c h).trans
  rw [show 400 * u * d = (d+d) * (100 * (u+u)) by ring]
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have := b.tpos
  exact add_le_add le_rfl (mul_le_mul (add_le_add hp.1 hq.1) (by linarith [hp.2,hq.2])
    (by positivity) (add_nonneg (p.size_nonneg.trans hp.1) (q.size_nonneg.trans hq.1)))

lemma views_fitₚ {u d e : ℝ} (p : PP X) (q : PP Y)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :

    Fitsₚ b (d*e) u (photo p.gen q.gen) ∧ Fitsₚ b (d*e) u (negative p.gen q.gen) := by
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

variable [ValuedVolumeLaws]

lemma defect_lowerₚ (p : PP X) (q : PP Y) :
    -defectₚ b p q ≤ 400 * (b.t + p.portLayout.rad + q.portLayout.rad) * (p.size * q.size) := by
  obtain ⟨hf,hn⟩ := views_fitₚ b p q le_rfl le_rfl le_rfl
  rw [defect_viewsₚ,neg_sub,sub_le_iff_le_add']
  refine Fitsₚ.mono b hf hn (ValuedColumnCost.one ..) ?_
  intro v x h
  rw [one_mulVec,one_mulVec]
  exact photo_implies_negative v x h

private lemma defect_liftₚ {u d e : ℝ} (p : PP X) (q : PP Y) (c : Lift p.gen)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hc : (enlarged p c).size ≤ d)
    (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :
    defectₚ b p q ≤ defectₚ b (enlarged p c) q + 800 * u * (d*e) := by
  obtain ⟨hf,hn⟩ := views_fitₚ b p q hp hq hu
  obtain ⟨hf',hn'⟩ := views_fitₚ b (enlarged p c) q hc hq hu
  change Fitsₚ _ _ _ (photo c.big q.gen) at hf'
  change Fitsₚ _ _ _ (negative c.big q.gen) at hn'
  have pos := Fitsₚ.mono b (Fitsₚ.push b hf' _ c.surj_spin) hf (ValuedColumnCost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.photo_implies v x h)
  have neg := Fitsₚ.mono b hn (Fitsₚ.push b hn' _ c.surj_spin) (ValuedColumnCost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.implies_negative v x h)
  rw [ValuedVolumeLaws.gl] at pos neg
  rw [defect_viewsₚ,defect_viewsₚ]
  change _ ≤ (negative c.big q.gen).totalₚ b - (photo c.big q.gen).totalₚ b + _
  linarith only [pos,neg]

theorem boundsₚ : Boundsₚ 1624 where
  nonneg := by norm_num
  lower b _ _ _ _ p q := by
    apply (defect_lowerₚ b p q).trans
    have := b.tpos
    have := p.portLayout.rad_nonneg
    have := q.portLayout.rad_nonneg
    rw [mul_assoc _ p.size q.size]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p.size_nonneg q.size_nonneg)
  upper b _ _ _ _ p q s t d e hp hq := by
    obtain ⟨i,ti,di⟩ := hp.liftₚ
    obtain ⟨j,tj,ej⟩ := hq.liftₚ
    let r := enlarged p i
    let l := enlarged q j
    let u := b.t + p.portLayout.rad + q.portLayout.rad + s + t
    have h : b.t + p.portLayout.rad + q.portLayout.rad ≤ u := by
      unfold u; linarith [hp.err_nonneg,hq.err_nonneg]
    have h' : b.t + q.portLayout.rad + r.portLayout.rad ≤ u := by
      rw [add_right_comm]; exact h
    have hu := (add_nonneg (add_nonneg b.tpos.le p.portLayout.rad_nonneg) q.portLayout.rad_nonneg).trans h
    have A := defect_liftₚ b p q i hp.card hq.card di h
    have B := defect_liftₚ b q r j hq.card di ej h'
    rw [defect_symmₚ b q r, defect_symmₚ b l r] at B
    have C := (tight_estimateₚ b r l ti tj (M := u) le_rfl).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul di ej l.size_nonneg hp.size_nonneg)
        (by positivity))
    change _ ≤ 1624 * u * d * e
    linarith only [A,B,C]

end TensorBound

open TensorBound

theorem ValuedInterchange.solve [ValuedVolumeLaws] : ValuedInterchange where
  bounds := ⟨_,TensorBound.boundsₚ⟩
  exact_left b _ _ _ _ g q := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    exact defect_zeroₚ ..
  exact_right b _ _ _ _ p g := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    rw [defect_symmₚ]
    exact defect_zeroₚ ..
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
