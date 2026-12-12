module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.DiskFamilies
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ShearDiskBound
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OperationBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.UnitaryInvariance
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.SectorBounds
-- reuse private auxiliary estimate & fiber algebra:
import all OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Volume and monotonicity for presentations

The estimates for one-parameter shears compare the total volumes of
positive primitive presentations.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume`.
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
variable [HasFullValueGroup]
open Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Gen

lemma total_duet_boundsₚ (g : Gen X) (h : Gen Y) (b : ValuedVolumeData)
    {r : ℝ} (hg : g.portLayout.rad ≤ r) (h_radius : h.portLayout.rad ≤ r) :
    (g.duet h).totalₚ b ∈ Set.Icc (g.totalₚ b + h.totalₚ b)
      (g.totalₚ b + h.totalₚ b + Fintype.card (X ⊕ Y) * r * Real.log 2) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h₁ := total_sigma_geₚ (g.duetPart h) b
  have h₂ := total_sigma_leₚ (g.duetPart h) b (r := r) (by rintro (_|_); exact hg; exact h_radius)
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h₁ h₂
  rw [duet, total_reindexₚ, add_comm (g.totalₚ b), Fintype.card_sum,
    add_comm (Fintype.card X), Nat.cast_add]
  exact ⟨h₁, h₂⟩

lemma total_le_costₚ (b : ValuedVolumeData) {g g' : Gen X} {M} {a : ℝ}
    (hc : ValuedColumnCost b.t g.portLayout g'.portLayout M a)
    (eq : g.mat = g'.mat * M) :
    g.totalₚ b ≤ g'.totalₚ b + Fintype.card X * (2 * a) := by
  refine (total_leₚ b eq hc.tpBank hc.op).trans ?_
  gcongr
  rw [mul_div_cancel₀ _ b.tpos.ne', two_mul]
  gcongr
  exact mul_le_of_le_one_right hc.nonneg log_two

end Gen

namespace PP

variable (b : ValuedVolumeData)

private lemma proof_ppₚ (g : Gen X) : g.pp.totalₚ b = g.totalₚ b := by
  have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
  rw [totalₚ, Gen.total_emptyₚ (g.pp.cond), sub_zero]
  exact g.total_reindexₚ b (Equiv.emptySum Empty X)

private lemma proof_emptyₚ [IsEmpty X] (p : PP X) : p.totalₚ b = 0 :=
  sub_eq_zero.mpr (p.gen.total_reindexₚ b (Equiv.sumEmpty _ X).symm).symm

private lemma proof_wireₚ (y : ℝ) [Nonempty X] : (PP.wire y X).totalₚ b = 0 := by
  rw [wire, proof_ppₚ, Gen.total_wireₚ]

private lemma proof_reindexₚ (p : PP X) (e : X ≃ Y) :
    (p.reindex e).totalₚ b = p.totalₚ b :=
  congrArg (· - p.cond.totalₚ b)
    (p.gen.total_reindexₚ b ((Equiv.refl _).sumCongr e.symm))

private lemma proof_glₚ [DecidableEq X] (p : PP X)
    (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).totalₚ b = p.totalₚ b + b.t * Real.log (ν M.det) := by
  simp only [totalₚ, push_cond]
  simp [push, Gen.total_pushₚ]
  abel

private lemma proof_shiftₚ [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shiftₚ b.t s).totalₚ b = p.totalₚ b + s * Fintype.card X := by
  rw [shiftₚ, proof_glₚ b, dilationₚ, det_smul, det_one, mul_one, map_pow, Real.log_pow,
    HasFullValueGroup.ν_exp, Real.log_exp,
    mul_comm _ (s / b.t), ← mul_assoc, mul_div_cancel₀ _ b.tpos.ne']

private lemma proof_fiberₚ [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).totalₚ b + p.fiber.totalₚ b = p.totalₚ b := by
  have e : p.fiber.gen.totalₚ b = p.gen.totalₚ b := p.gen.total_reindexₚ b (Equiv.sumAssoc ..)
  rw [totalₚ, totalₚ, totalₚ, push_cond, flag_gen, e]
  abel

private lemma proof_sigmaₚ {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(sigma p).totalₚ b - ∑ i, (p i).totalₚ b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I) := by
  have e : (sigma p).gen.totalₚ b = (Gen.sigma fun i => (p i).gen).totalₚ b :=
    Gen.total_reindexₚ _ b (Equiv.sigmaSumDistrib _ _).symm
  simp only [totalₚ, e, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (sub_nonneg.mpr
      (Gen.total_sigma_geₚ (fun i => (p i).cond) b))).trans
        (sub_le_iff_le_add'.mpr (Gen.total_sigma_leₚ _ b hr))
  · refine ((sub_le_self _ (sub_nonneg.mpr (Gen.total_sigma_geₚ _ b))).trans
      (sub_le_iff_le_add'.mpr (Gen.total_sigma_leₚ (fun i => (p i).cond) b hr))).trans ?_
    have hr0 : 0 ≤ r := (PortLayout.rad_nonneg _).trans (hr Classical.ofNonempty)
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := I)))
    gcongr
    rw [size_eq]
    simp

open Sail

/-- The disk estimate. -/
private lemma disk_estₚ [DecidableEq X] {p q : PP X} {E} {a}
    (hc : ValuedColumnCost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    (p.gen.duet q.cond).totalₚ b ≤ (p.cond.duet q.gen).totalₚ b +
      Fintype.card (Rows p q) * (2 * (a + (2 * (p.portLayout.rad + q.portLayout.rad) + b.t))) := by
  rw [← Gen.total_reindexₚ _ _ (zeroReorder p q), ← family_zero]
  have h₀ : (family p q 0).totalₚ b ≤ (family p q 1).totalₚ b := by
    rcases isEmpty_or_nonempty (Rows p q) with he|he
    · simp [Gen.total_emptyₚ]
    unfold Gen.totalₚ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_ciInf fun u => (Gen.vol_leₚ _ _ u).trans ?_
    unfold Gen.feeₚ
    gcongr
    · exact Gen.face_posₚ ..
    · rw [Gen.face_eqₚ, Gen.face_eqₚ]
      exact b.price.shear_zero_le_one p q (b.hub u)
  refine h₀.trans ?_
  obtain ⟨T, hT, hd, S, hs, eq⟩ := boundaryₚ p q b.tpos hc h (z := 1) (by simp)
  have k : ((family p q 1).push T hT).totalₚ b ≤ (tip p q).totalₚ b + _ :=
    Gen.total_le_costₚ b hs eq.symm
  rw [Gen.total_pushₚ, hd, Real.log_one, mul_zero, add_zero] at k
  exact k

private lemma proof_monoₚ [DecidableEq X] {p q : PP X} {E} {a}
    (hc : ValuedColumnCost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.totalₚ b ≤ q.totalₚ b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a)) := by
  have hp := le_add_of_nonneg_right (a := p.portLayout.rad) q.portLayout.rad_nonneg
  have hq := le_add_of_nonneg_left (a := q.portLayout.rad) p.portLayout.rad_nonneg
  rw [totalₚ, totalₚ, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
    sub_le_iff_le_add', ← add_assoc]
  calc
    _ ≤ _ := (Gen.total_duet_boundsₚ p.gen q.cond b hp hq).1
    _ ≤ _ := disk_estₚ b hc h
    _ ≤ _ := add_le_add (Gen.total_duet_boundsₚ p.cond q.gen b hp hq).2 le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      refine overhead (Nat.cast_nonneg _) ?_
        (p.portLayout.rad_nonneg.trans hp) b.tpos.le hc.nonneg
      simp [size]

end PP

theorem ValuedVolumeLaws.sound : ValuedVolumeLaws where
  pp b := PP.proof_ppₚ b
  empty b := PP.proof_emptyₚ b
  wire b y _ := PP.proof_wireₚ b y
  reindex b := PP.proof_reindexₚ b
  gl b := PP.proof_glₚ b
  shift b := PP.proof_shiftₚ b
  fiber b := PP.proof_fiberₚ b
  sigma b := PP.proof_sigmaₚ b
  mono b := PP.proof_monoₚ b

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

theorem ValuedLatticeTheory.holds : ValuedLatticeTheory where
  sound := by
    intro νinst
    have hk := ValuedArrowLaws.sound
    have ht := ValuedVolumeLaws.sound
    exact ValuedLatticeLaws.of_totals

end OAI.NumberTheory.Transcendence.PadicSchanuel
