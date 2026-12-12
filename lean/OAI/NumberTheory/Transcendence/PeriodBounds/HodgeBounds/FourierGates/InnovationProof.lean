module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Innovation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ChopProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ColumnMasks
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScaling

/-!
# Windows proof

Reuses flag and spin arguments. Earlier phase lemma and further
credits now in ReelProof; get the relevant results via LouverAmplified.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Window Pitch.Stock

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
variable {F : Pod ι} {c : Pitch F} {s : c.Stock}
variable {X : Safe F.C.mood}

open VariableWindows (namesFixed cutStage cut_eq)

namespace Board

variable (w : Board ι)
variable (p : Fin w.P)

private abbrev beam (x : Hall F.C (w.Belt F ◇ X)) := cutStage (w.turns F) x
private abbrev beamAt (x : Hall F.C (w.Belt F ◇ X)) :=
  cutStage (w.proj F p) (cutStage (w.cond F p) x)

private abbrev shutter (x : Hall F.C (w.Belt F ◇ X)) :=
  w.beamAt p (w.beam x)

private abbrev ranGate (w : Board ι) (F : Pod ι) (X : Safe F.C.mood) :
    beltP w.P w.m ◇ X.post ⇝ beltP w.P w.m ◇ X.post :=
  dftGate w.N ⨷ idG

private abbrev ran (x : Hall F.C (w.Belt F ◇ X)) :=
  run (X := Cell F.W) (w.ranGate F X) x.toCell

private lemma beam_cell (x : Hall F.C (w.Belt F ◇ X)) :
    (w.beam x).toCell = w.ran x := by
  symm
  refine (Cell.pushes_run (W := F.W) (w.ranGate F X) x.toCell).unique ?_
  exact cut_eq (w.turns F) x

private lemma beamAt_cell (x : Hall F.C (w.Belt F ◇ X)) :
    (w.beamAt p x).toCell =
      scan (W := F.W) (m := w.m) (X := X.post) p x.toCell := by
  symm
  refine (scan_pushes p _).unique ?_
  rw [(scanTail_pulls (W := F.W) (m := w.m) (X := X.post) p x.toCell).unique
    (cut_eq (w.cond F p) x)]
  exact cut_eq (w.proj F p) _

private lemma shutter_cell (x : Hall F.C (w.Belt F ◇ X)) :
    (w.shutter p x).toCell =
      scan (W := F.W) (m := w.m) (X := X.post) p (w.ran x) := by
  rw [shutter, beamAt_cell, beam_cell]

private lemma modes_bends (t : s.Tray)
    (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) :
    w.modes (s.bends t x) = s.bends t (w.beam x) :=
  (cuts _).fits.2 _ _ _ (cut_eq (w.turns F) x)

private lemma I_bends (t : s.Tray)
    (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) :
    w.I p (s.bends t x) = s.bends t (w.shutter p x) :=
  VariableWindows.bends (namesFixed w F p) t x

/-- Stage computation. -/
public lemma I_bends_cell (t : s.Tray)
    (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) :
    ∃ z, w.I p (s.bends t x) = s.bends t z ∧
      z.toCell = scan (W := F.W) (m := w.m) (X := (X ◇ t.reg).post) p
        (run (dftGate w.N ⨷ idG) x.toCell) :=
  ⟨_, w.I_bends p t x, w.shutter_cell ..⟩

private lemma modes_solo (x : Hall F.C (w.Belt F ◇ X)) :
    w.modes (s.solo x) = s.solo (w.beam x) :=
  (cuts _).solo _ _ (cut_eq ..)

private lemma probeAt_solo (x : Hall F.C (w.Belt F ◇ X)) :
    w.probeAt p (s.solo x) = s.solo (w.beamAt p x) := by
  rw [probeAt, (cuts _).solo _ _ (cut_eq ..)]
  exact (cuts _).solo _ _ (cut_eq ..)

private lemma cm : Continuous (w.modes (s := s) (X := X)) :=
  (cuts _).fits.1

public lemma continuous_I : Continuous (w.I (s := s) (X := X) p) :=
  VariableWindows.continuousRead (namesFixed w F p)

private lemma closed : IsClosed {y : s.P (w.Belt F ◇ X) | w.Mark y} := by
  unfold Mark Antitone
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  rw [← show {x : s.P (w.Belt F ◇ X) | gap (w.I b x) (w.I a x) ≤ 0} =
    {x | w.I b x ≤ w.I a x} from Set.ext (fun x => gap_le_zero (x := w.I b x) (y := w.I a x))]
  exact isClosed_le (continuous_gap_comp (w.continuous_I _) (w.continuous_I _))
    continuous_const

private lemma beam_rep (x : Hall F.C X) :
    w.beam (hallO _ _ ⊠ x) = hallO _ _ ⊠ x := by
  apply Zone.isometry_toCell.injective
  rw [beam_cell, ran, Zone.toCell_pack, Zone.toCell_hallO]
  exact run_dft_repeat w.N x.toCell

private lemma modes_copies (x : s.P X) : w.modes (s.copies _ x) = s.copies _ x := by
  refine Whole.induction F.C c.l
    (isClosed_eq (w.cm.comp (continuous_copies _)) (continuous_copies _)) ?_ x
  intro t x
  change w.modes (s.copies _ (s.place t x)) = s.copies _ (s.place t x)
  rw [copies_place, modes_bends, beam_rep]

private lemma shutter_rep (x : Hall F.C X) :
    w.shutter p (hallO _ _ ⊠ x) = hallO _ _ ⊠ x := by
  apply Zone.isometry_toCell.injective
  rw [shutter, beam_rep, beamAt_cell]
  rw [Zone.toCell_pack, Zone.toCell_pack, Zone.toCell_hallO, Zone.toCell_hallO]
  exact scan_repeat p (m := w.m) x.toCell

public lemma I_copies (x : s.P X) : w.I p (s.copies _ x) = s.copies _ x := by
  refine Whole.induction F.C c.l (isClosed_eq
    ((w.continuous_I p).comp (continuous_copies _)) (continuous_copies _)) ?_ x
  intro t x
  change w.I p (s.copies _ (s.place t x)) = s.copies _ (s.place t x)
  rw [copies_place, I_bends, copies_place, shutter_rep]

private lemma calls (y z : s.P (w.Belt F ◇ X)) (a : ℝ) :
    (∑ p, call (w.I p y) (w.I p z) a) / w.P ≤ call y z a := by
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))).mpr
    (VariableWindows.called (namesFixed w F) a y z)

public lemma flag : Flag (w.I (s := s) (X := X)) :=
  VariableWindows.flag (namesFixed w F)

public lemma I_dist (y z : s.P (w.Belt F ◇ X)) :
    (∑ p, dist (w.I p y) (w.I p z)^2) / w.P ≤ dist y z ^ 2 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _) : 0 < (w.P:ℝ)), mul_comm _ (w.P:ℝ)]
  exact w.flag.dist_sum_le y z

private lemma all_bound {y : s.P (w.Belt F ◇ X)} (hy : w.Mark y)
    (d : s.P (w.Rack F ◇ X)) :
    dist (w.I p y) d ^ 2 ≤ w.factor p * ((∑ q, dist (w.I q y) d ^ 2) / w.P) := by
  let a := w.P - (p.val : ℝ)
  let b := p.val + (1 : ℝ)
  have hp : 0 < (w.P : ℝ) := by exact_mod_cast p.pos
  have hk : 0 < min a b :=
    lt_min (sub_pos.mpr (by exact_mod_cast p.isLt)) (by unfold b; positivity)
  have h : w.P / min a b ≤ w.factor p := by
    cases le_total a b with
    | inl g => rw [min_eq_left g]; exact le_max_left _ _
    | inr g => rw [min_eq_right g]; exact le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [div_mul_div_comm, mul_comm (min a b), mul_div_mul_left _ _ hp.ne',
    le_div_iff₀ hk, mul_comm _ (min a b)]
  exact middle_le (.inr hy) d p (min_le_right ..) (min_le_left ..)

variable (s X) in
private lemma estimates (r : ℝ) : w.Estimates s X r := by
  have mid {y : s.P (w.Belt F ◇ X)} (hy : w.Mark y) (d) :
      (r * dist (w.I w.mid y) d)^2 ≤ 2 * ((∑ q, (r * dist (w.I q y) d)^2) / w.P) := by
    simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_div_assoc, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (half_le_twice_avg (.inr hy) d w.mid rfl) (sq_nonneg _)
  refine ⟨fun y z => ?_, fun p {_} hy d => ?_, mid, fun {_} hy d => ?_⟩
  · simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (w.I_dist y z) (sq_nonneg _)
  · simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_div_assoc, mul_left_comm (w.factor p)]
    exact mul_le_mul_of_nonneg_left (w.all_bound p hy d) (sq_nonneg _)
  · rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.le_sqrt_of_sq_le (mid hy d)

omit [OperatorBounds] [Stabilize.{1,1}] in
private lemma midpoint (h : Even w.P) : w.factor w.mid = 2 := by
  have g : 2 * w.mid.val = w.P := Nat.mul_div_cancel' (even_iff_two_dvd.mp h)
  have e : (2 : ℝ) * w.mid.val = w.P := by exact_mod_cast g
  have hp : 0 < w.P - (w.mid.val : ℝ) := sub_pos.mpr (by exact_mod_cast w.mid.isLt)
  rw [factor, show w.P / (w.P - (w.mid.val : ℝ)) = 2 from
    (div_eq_iff hp.ne').mpr (by linarith)]
  apply max_eq_left
  rw [div_le_iff₀ (by positivity : 0 < w.mid.val + (1 : ℝ))]
  linarith

/-! ## Marking -/

private lemma bends_mark (t : s.Tray) (x : Hall F.C (w.Belt F ◇ X ◇ t.reg))
    (h : Antitone fun p : Fin w.P => scan (m := w.m) p (w.ran x)) :
    w.Mark (s.bends t x) := by
  intro p q e
  dsimp only
  rw [I_bends, I_bends, (bills_bends t).le_iff, ← Zone.toCell_le,
    shutter_cell, shutter_cell]
  exact h e

public lemma array_mark (hc : Batch.Cheap F.W.toPace w.all) {x} {y : s.P (w.Belt F ◇ X)}
    (h : ArrayOf (w.Belt F) x y) : w.Mark y := by
  apply w.closed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨_,_,⟨t,_,z,g,_,rfl⟩,_,d⟩ := h _ (half_pos he)
  exact ⟨_, w.bends_mark t z (DigitRing.antitone g hc), d.trans_lt (half_lt_self he)⟩

public lemma attach_I {r u : c.Stock} (h : Couple s r u)
    {Y : Safe F.C.mood} (y : s.P (w.Belt F ◇ X)) (z : r.P Y) :
    w.I p (h.attach y z) = h.attach (w.I p y) z := by
  unfold I probeAt modes
  rw [(cuts _).attach, (cuts _).attach, (cuts _).attach]

variable (s X) in
private lemma laws : w.Laws s X where
  array hc h := w.array_mark hc h
  raw_solo := VariableWindows.mono_solo (namesFixed w F)
  raw_bends := VariableWindows.mono_bends (namesFixed w F)
  closed := w.closed
  attach h Y y z := by
    refine ⟨fun p => w.attach_I p h y z, fun hm p q e => ?_⟩
    dsimp only
    rw [attach_I, attach_I]
    let T := table F.C c.l
    exact (T.bills_gate _).le_iff.mpr ((T.bills_tensor _ z).le_iff.mpr (hm e))
  modes_solo y := ⟨_,w.modes_solo y,w.beam_cell y⟩
  probeAt_solo p y := ⟨_,w.probeAt_solo p y,w.beamAt_cell p y⟩
  modes_copies := w.modes_copies
  copies := w.I_copies
  call_sum := w.calls
  midpoint := w.midpoint
  estimates := w.estimates s X

end Board

omit [OperatorBounds] [Stabilize.{1,1}] in
public theorem windowInequalities : WindowInequalities where
  waves n := ⟨dft_conjTranspose_apply, dft_conjTranspose_mul n, dft_mul_conjTranspose n,
    norm_dft_apply_le, norm_dft_conjTranspose_apply_le⟩
  formulas _ _ x y := ⟨fun t => by rw [call_eq_gap, gap, sup_comm], Priced.dist_sq x y⟩
  laws s w X := w.laws s X

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
