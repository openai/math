module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.FrameImage
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Filtration
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations

/-!
# Interpolation of frame images

Intersect an interpolating family with one component of a split filtration, apply a constant
matrix and take the join with a fixed object. These operations preserve one-sided
interpolation inequalities. Constancy of length then gives interpolation for the resulting
family.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N)

/-- HorizontalDisc interpolation input. -/
def DiscMotion : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I),
    Disc (fun z =>
      ((wire M (b.see z).val).push (lineup fun i => s.p (b.degree i))).val)

variable (m : Mode)

lemma moving {e : I → ℕ} (he : ∀ i, e i ≤ N)
    {g : GL I (UltraGerm M.U ℂ)} (hg : M.K.log.Guard .sub g) :
    (wire M g.val).push (s.rowsAt m e) =
      (wire M g.val).push (lineup fun i => s.p (e i)) ⊓ s.W m I ∧
    score.length ((wire M g.val).push (s.rowsAt m e)) = score.length (s.rowsAt m e) := by
  have hi : Into g.val := ⟨hg.val, _, hg.rev, Units.inv_mul _⟩
  have ho : Onto g.val := ⟨hg.val, _, hg.rev, Units.mul_inv _⟩
  constructor
  · rw [rowsAt_eq, ← RankAdjunction.push_proj, hi.repeat_pull (s.axis_maxwell _)]
  · have low := (wire M g.val).push_mono (s.lowRows m he)
    rw [ho.repeat_push (s.maxwell _)] at low
    have h := (wire M g.val).rank (s.rowsAt m e) (s.P I)
    rwa [hi.repeat_pull (s.maxwell _), score.gap low, score.gap (s.lowRows m he),
      sub_left_inj] at h

lemma moving_disc (hr : s.DiscMotion) (b : HorizontalDisc M.U I) (he : ∀ i, b.degree i ≤ N) :
    Disc (fun z => ((wire M (b.see z).val).push (s.rowsAt m b.degree)).val) := by
  have h (z) := s.moving m he (b.guard M.K.log z)
  have hs := (hr b).superDisc.inf (Disc.const (s.W m I).band).superDisc
  refine (hs.congr (fun z => ?_)).disc (a := score.length (s.rowsAt m b.degree)) (fun z => ?_)
  · exact congrArg BoundedObject.val (h z).1.symm
  · exact (h z).2

variable {d : WeightScale M.K}

/-- Freedom of adapted basis for the imprint formula. -/
lemma individually_eq
    {X : Profile M.U I} (hX : X.ScaledTame d S N)
    (e : I → ℕ) (he : (m.frame X).degree = e)
    (C g : GL I (UltraGerm M.U ℂ))
    (halign : PreservesFlag e e ((m.frame X).coor * (C * g).val))
    (C' : GL I (UltraGerm M.U ℂ)) (hC' : (d.D X.wt)⁻¹ * C = C')
    {a : ℝ} (ha : m.Ready M.K S a C')
    (hg : M.K.log.Guard .sub g) :
    s.individually d m X = s.P I ⊔
      (wire M (m.shade S a • C'.val)).push
        ((wire M g.val).push (s.rowsAt m e)) := by
  let F : Frame I (UltraGerm M.U ℂ) := ⟨e,C' * g⟩
  have hd : (m.scaled d X).degree = F.degree := he
  have hF : s.FrameImage m F (s.imageAt m F a) :=
    ⟨hd ▸ m.degree_le hX,a,ha.perturb hg,rfl⟩
  have harr : F.Arrow (m.scaled d X) 1 := by
    rw [Frame.Arrow, hd, Frame.Twist, Matrix.mul_one]
    change PreservesFlag e e (((d.dress X.wt (m.frame X).basis)⁻¹).val * (C' * g).val)
    rw [← hC', ← WeightScale.dress_inv, WeightScale.dress,
      ← Units.val_mul, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel_left,
      Units.val_mul, Units.val_mul]
    exact (d.keeps X.wt e).inv.mul halign
  have hx := s.each m hX
  rw [← hF.eq_of_le hx (hF.le hx (.strict LogScale.All.sub_one harr)) hd.symm,
    imageAt, ← RankAdjunction.comp_push, ← wire_mul ha.2.1 hg.val, Matrix.smul_mul]
  rfl

variable {X : DiscPoints ι → Profile M.U I}

lemma individually_sub (hr : s.DiscMotion) (h : Interpolable d S N X) :
    SubDisc (fun z => (s.individually d m (X z)).val) := by
  let z₀ : DiscPoints ι := still ι
  obtain ⟨b,C,hb,a,ha⟩ : ∃ (b : HorizontalDisc M.U I) (C : GL I (UltraGerm M.U ℂ)),
      b.Align C (fun z => m.frame (X z)) ∧
      ∃ a, m.Ready M.K S a ((d.D (X z₀).wt)⁻¹ * C) := by
    cases m
    · obtain ⟨b,C,hC,hb⟩ := h.act
      exact ⟨b,C,hb,(ready_active s.mid
        (((d.mild_D _).inv.stepUp s.mid.lower).toMild.mul hC)).exists⟩
    · obtain ⟨b,C,hC,hb⟩ := h.dorm
      exact ⟨b,C,hb,1, ready_dormant (hC _) one_pos⟩
  have hd : ∀ i, b.degree i ≤ N := by
    rw [← hb.degree z₀]
    exact m.degree_le (h.tame _)
  let C' := (d.D (X z₀).wt)⁻¹ * C
  have hmove := s.moving_disc m hr b hd
  have hpush := hmove.subDisc.back (MatrixBounds.q_quasi (M := M) (m.shade S a • C'.val))
  refine ((Disc.const (s.P I).band).subDisc.sup hpush).congr (fun z => ?_)
  exact congrArg BoundedObject.val (s.individually_eq m (h.tame z)
    _ (hb.degree z) C _ (hb.coor z)
    C' (by rw [h.wt z z₀]) ha (b.guard _ z)).symm

lemma loss_const (h : Interpolable d S N X) (z z' : DiscPoints ι) :
    s.loss (X z) = s.loss (X z') := by
  obtain ⟨_,_,_,ha⟩ := h.act
  obtain ⟨_,_,_,hd⟩ := h.dorm
  unfold loss Profile.degreeSum
  rw [h.wt z z', ha.degree z, ha.degree z', hd.degree z, hd.degree z']

lemma combine_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.combine d (X z)).val) := by
  have hs : SubDisc (fun z => (s.combine d (X z)).val) :=
    (s.individually_sub active hr h).sup (s.individually_sub dormant hr h)
  refine hs.disc (a := score.length (s.combine d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_combine (h.tame _), s.length_combine (h.tame _),
    s.loss_const h z (still ι)]

lemma total_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.total d (X z)).val) := by
  have hc := s.combine_disc hr h
  have hs : SuperDisc (fun z => (s.total d (X z)).val) :=
    hc.superDisc.inf (hc.relabel (.addEquiv (fun _ => ComplexDigits.bar ..))).superDisc
  refine hs.disc (a := score.length (s.total d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_total (h.tame _), s.length_total (h.tame _),
    s.loss_const h z (still ι)]

end SplitFiltration

/-! ## From a signal to split scenes -/

/-- All scene properties needed for the cut and construction of
`Measurement`. -/
structure SplitFiltration.RegularSplit (s : SplitFiltration M S N) (η : ℝ) : Prop where
  zero : (s.p 0).val = FullRegister.marker M Unit
  resolved : Signs.Resolved s.foot.val (s.p 0).val
  ripple : s.DiscMotion
  inc : ∀ j < N, s.cost (j+1) - s.cost j ∈ Set.Icc η 1

variable {β' η : ℝ}

lemma ActiveFiltration.exists_regularSplit (l : ActiveFiltration M β' η) (h' : β' < 1) (N : ℕ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < β' → β ∉ bad →
        ∃ s : SplitFiltration M (M.K.pow β lo) N, s.RegularSplit η := by
  let p (j : ℕ) : BoundedObject M Unit := ⟨l.p j,l.band j⟩
  have anti : Antitone p := fun _ _ h => l.anti h
  have maxwell (j) : (p j).Maxwell := maxwell_iff.mpr (l.maxwell _)
  have degree (n : ℕ) : score.length (p 0) - score.length (p n) = n := by
    induction n with
    | zero => rw [sub_self, Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← ih, ← sub_add_sub_cancel (score.length (p 0)) (score.length (p n))]
      exact congrArg _ (l.cost n)
  have le := anti (Nat.zero_le N)
  obtain ⟨bad,hbad,hgen⟩ := generic_fitting (maxwell N) (maxwell 0) le
    (c := N) (by rw [score.gap le, degree, map_natCast])
  refine ⟨bad,hbad,?_⟩
  intro β lo lt hβ
  obtain ⟨i,j,hfit⟩ := hgen _ lo (lt.trans h') hβ
  let s : SplitFiltration M (M.K.pow β lo) N := {
    mid := IntermediateScale.pow _ lo (lt.trans h')
    p := p
    axis := fun
      | .active => i
      | .dormant => j
    anti := anti
    degree := degree
    maxwell := maxwell
    tight := l.tight
    transv n := BoundedObject.ext (l.transverse n)
    fitting ha := hfit _ ha
  }
  refine ⟨s,l.zero,l.resolved N,fun b => l.disc b,fun n hn => ⟨?_,s.inc_le hn⟩⟩
  obtain ⟨t,ht,ht'⟩ := LogScale.pow_shade_factor (K := M.K) lo h' lt 1 one_pos
  rw [← algebraMap_le_algebraMap (β := RealGerm M.U)]
  refine le_trans ?_ (s.inc_lower hn ht)
  rw [← ht', ← D_val]
  exact l.active (lo.trans lt) n

/-! ## Helpers toward the cut -/

open WeightCut

omit [StateSpace.Facts] in
lemma realEntries_dyadic {u : Ultrafilter ι} (K : LogScale u) (w : I → ℕ) (v : J → ℕ)
    (z : ι → Matrix J I ℤ) :
    RealEntries ((dial K).turn w v ((matrixGerm u z).map (glow u))) := by
  intro j i
  rw [turn_entry 0 K 0]
  let r (e : ℕ) (k : ι) := start 0 e (K.height k) 0
  refine ⟨fun k => (z k j i : ℝ) * (2 ^ r (w i) k / 2 ^ r (v j) k), ?_⟩
  push_cast
  rfl

namespace SplitFiltration

variable (s : SplitFiltration M S N) (d : WeightScale M.K)

lemma lamp :
    s.total d (paired (fun _ : I => 0) 1) = s.B I := by
  refine s.total_zero (paired_tame s.mid (fun _ => Nat.zero_le _) ?_) ?_
  · rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · rw [loss, paired_degreeSum]
    simp [paired]

lemma size_after (R : ℕ) {X : Profile M.U I} (h : X.ScaledTame d S N)
    (y : RealGerm M.U)
    (hgap :
      algebraMap ℝ _ (2 * ∑ i, ((R : ℝ) + (X.wt i : ℝ))) - y =
        score.length (s.B I) - score.length (s.total d X)) :
    y = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum s.cost)) := by
  rw [s.length_total h] at hgap
  rw [← sub_eq_of_eq_add (sub_eq_iff_eq_add'.mp hgap), ← map_sub, ← mul_sub, loss,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (R : ℝ), sub_sub_eq_add_sub, add_sub_right_comm,
    add_sub_cancel_right]

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
