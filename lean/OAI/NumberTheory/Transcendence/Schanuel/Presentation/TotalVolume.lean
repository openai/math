module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLaws

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma log_two : Real.log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

namespace Gen

lemma total_duet_bounds (g : Gen X) (h : Gen Y) (b : VolumeData)
    {r : ℝ} (hg : g.portLayout.rad ≤ r) (hh : h.portLayout.rad ≤ r) :
    (g.duet h).total b ∈ Set.Icc (g.total b + h.total b)
      (g.total b + h.total b + Fintype.card (X ⊕ Y) * r * Real.log 2) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h₁ := total_sigma_ge (g.duetPart h) b
  have h₂ := total_sigma_le (g.duetPart h) b (r := r) (by rintro (_|_); exact hg; exact hh)
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h₁ h₂
  rw [duet, total_reindex, add_comm (g.total b), Fintype.card_sum,
    add_comm (Fintype.card X), Nat.cast_add]
  exact ⟨h₁,h₂⟩

lemma total_le_cost (b : VolumeData) {g g' : Gen X} {M} {a : ℝ}
    (hc : Cost b.t g.portLayout g'.portLayout M a)
    (eq : g.mat = g'.mat * M) :
    g.total b ≤ g'.total b + Fintype.card X * (2 * a) := by
  refine (total_le b eq hc.tpBank hc.op).trans ?_
  gcongr
  rw [mul_div_cancel₀ _ b.tpos.ne', two_mul]
  gcongr
  exact mul_le_of_le_one_right hc.nonneg log_two

end Gen

namespace PP

omit [Fintype Y] in
lemma push_cond (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  unfold cond push Gen.rows Gen.push
  dsimp
  congr 1
  ext x c
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

variable (b : VolumeData)

private lemma proof_pp (g : Gen X) : g.pp.total b = g.total b := by
  have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
  rw [total, Gen.total_empty (g.pp.cond), sub_zero]
  exact g.total_reindex b (Equiv.emptySum Empty X)

private lemma proof_empty [IsEmpty X] (p : PP X) : p.total b = 0 :=
  sub_eq_zero.mpr (p.gen.total_reindex b (Equiv.sumEmpty _ X).symm).symm

private lemma proof_wire (y : ℝ) [Nonempty X] : (PP.wire y X).total b = 0 := by
  rw [wire, proof_pp, Gen.total_wire]

private lemma proof_reindex (p : PP X) (e : X ≃ Y) :
    (p.reindex e).total b = p.total b :=
  congrArg (· - p.cond.total b)
    (p.gen.total_reindex b ((Equiv.refl _).sumCongr e.symm))

private lemma proof_gl [DecidableEq X] (p : PP X)
    (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).total b = p.total b + b.t * Real.log ‖M.det‖ := by
  simp only [total, push_cond]
  simp [push, Gen.total_push]
  abel

private lemma proof_shift [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shift b.t s).total b = p.total b + s * Fintype.card X := by
  rw [shift, proof_gl b, dilation, det_smul, det_one, mul_one, norm_pow, Real.log_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp,
    mul_comm _ (s / b.t), ← mul_assoc, mul_div_cancel₀ _ b.tpos.ne']

private lemma flag_gen [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).gen = p.fiber.cond := by
  unfold push Gen.push cond fiber Gen.rows
  dsimp
  congr 1
  ext (k|x) c <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma proof_fiber [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).total b + p.fiber.total b = p.total b := by
  have e : p.fiber.gen.total b = p.gen.total b := p.gen.total_reindex b (Equiv.sumAssoc ..)
  rw [total, total, total, push_cond, flag_gen, e]
  abel

private lemma proof_sigma {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(sigma p).total b - ∑ i, (p i).total b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I) := by
  have e : (sigma p).gen.total b = (Gen.sigma fun i => (p i).gen).total b :=
    Gen.total_reindex _ b (Equiv.sigmaSumDistrib _ _).symm
  simp only [total, e, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (sub_nonneg.mpr
      (Gen.total_sigma_ge (fun i => (p i).cond) b))).trans
        (sub_le_iff_le_add'.mpr (Gen.total_sigma_le _ b hr))
  · refine ((sub_le_self _ (sub_nonneg.mpr (Gen.total_sigma_ge _ b))).trans
      (sub_le_iff_le_add'.mpr (Gen.total_sigma_le (fun i => (p i).cond) b hr))).trans ?_
    have hr0 : 0 ≤ r := (PortLayout.rad_nonneg _).trans (hr Classical.ofNonempty)
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := I)))
    gcongr
    rw [size_eq]
    simp

open Sail

/-- The disk estimate. -/
private lemma disk_est [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    (p.gen.duet q.cond).total b ≤ (p.cond.duet q.gen).total b +
      Fintype.card (Rows p q) * (2 * (a + (2 * (p.portLayout.rad + q.portLayout.rad) + b.t))) := by
  rw [← Gen.total_reindex _ _ (zeroReorder p q), ← family_zero]
  have hdiff := diff_matrix p q
  have hf := Gen.dsh_total b (Sail.portLayout p q) (s := Metric.closedBall 0 1) (surj_matrix p q)
    (fun i j => (hdiff i j).continuous.continuousOn) (fun i j => (hdiff i j).differentiableOn)
  refine hf.le_const_closedBall zero_lt_one ?_ 0 (by simp)
  intro z hz'
  have hz : ‖z‖ = 1 := by simpa using hz'
  obtain ⟨T,hT,hd,S,hs,eq⟩ := boundary p q b.tpos hc h hz
  have k : ((family p q z).push T hT).total b ≤ (tip p q).total b + _ :=
    Gen.total_le_cost b hs eq.symm
  rw [Gen.total_push, hd, Real.log_one, mul_zero, add_zero] at k
  exact k

private lemma overhead {m n r t a : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    m * r * Real.log 2 + m * (2 * (a + (2*r + t))) ≤ n * (100 * (r + t + a)) := by
  rw [mul_assoc, ← mul_add]
  apply (mul_le_mul_of_nonneg_left _ hm).trans
    (mul_le_mul_of_nonneg_right hmn (by positivity))
  linarith [mul_le_of_le_one_right hr log_two]

private lemma proof_mono [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.total b ≤ q.total b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a)) := by
  have hp := le_add_of_nonneg_right (a := p.portLayout.rad) q.portLayout.rad_nonneg
  have hq := le_add_of_nonneg_left (a := q.portLayout.rad) p.portLayout.rad_nonneg
  rw [total, total, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
    sub_le_iff_le_add', ← add_assoc]
  calc
    _ ≤ _ := (Gen.total_duet_bounds p.gen q.cond b hp hq).1
    _ ≤ _ := disk_est b hc h
    _ ≤ _ := add_le_add (Gen.total_duet_bounds p.cond q.gen b hp hq).2 le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      refine overhead (Nat.cast_nonneg _) ?_
        (p.portLayout.rad_nonneg.trans hp) b.tpos.le hc.nonneg
      simp [size]

end PP

theorem Totals.of_estimates : Totals where
  pp b := PP.proof_pp b
  empty b := PP.proof_empty b
  wire b y _ := PP.proof_wire b y
  reindex b := PP.proof_reindex b
  gl b := PP.proof_gl b
  shift b := PP.proof_shift b
  fiber b := PP.proof_fiber b
  sigma b := PP.proof_sigma b
  mono b := PP.proof_mono b

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
