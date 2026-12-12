module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowPresentation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ChopProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Actual
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics

/-!
# Scaling and extension for the variable windows

With code adaptations from (earlier) FourierGates.IrisProof and ReelProof.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariableWindows
open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice Circuit TensorArrays Pitch.Stock

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}
variable {w : VariableWindows F} {X : Safe F.C.mood} {p : w.Index} {c : Pitch F} {s : c.Stock}

section Model
omit [Stabilize.{1,1}]

variable {Y : Safe F.C.mood} {x : Hall F.C X} {y : Hall F.C Y} {a}

private lemma push (h : Models a x) (M)
    (g : Pushes x.toCell y.toCell M) :
    Models (fun i => (a i).push (M i) (g.surj i)) y := by
  obtain ⟨t,k⟩ := h
  refine ⟨(t.rescale g.peer.fits).push _ _ _ (fun _ => InMat.top), ?_⟩
  rw [TensorArrays.Tray.lat_push _ (t.rescale g.peer.fits) _ _ _ (fun _ => InMat.top),
    TensorArrays.Tray.lat_rescale _ t, k]
  exact g.push

private lemma pull (h : Models a x) (M)
    (g : Pulls y.toCell x.toCell M) :
    Models (fun i => (a i).pull (M i) (g.inj i) InMat.top) y := by
  obtain ⟨t,k⟩ := h
  refine ⟨(t.rescale g.peer.back).pull _ _ _ (fun _ => InMat.top), ?_⟩
  rw [TensorArrays.Tray.lat_pull _ (t.rescale g.peer.back) _ _ _ (fun _ => InMat.top),
    TensorArrays.Tray.lat_rescale _ t, k]
  exact g.pull

end Model

variable (l : w.Label p)
section
variable {A B : Safe F.C.mood}
public def cutStage (c : Chop F A B) (x : Hall F.C (A ◇ X)) :=
  ((cuts c).registry x).exists.choose
public lemma cut_eq (c : Chop F A B) (x : Hall F.C (A ◇ X)) :
    c.sends x (cutStage c x) := ((cuts c).registry x).exists.choose_spec

@[expose] public def stage (x : Hall F.C (w.belt ◇ X)) :=
  cutStage l.window (cutStage l.edge (cutStage w.turn x))

private lemma out {x : Hall F.C (w.belt ◇ X)} {a} (h : Models a x) :
    Models (fun i => l.ip X.toFrame i (a i)) (stage l x) :=
  push (pull (push h _ (cut_eq w.turn _)) _ (cut_eq l.edge _)) _ (cut_eq l.window _)

public lemma bends (t : s.Tray) (x : Hall F.C (w.belt ◇ X ◇ t.reg)) :
    w.read l (s.bends t x) = s.bends t (stage l x) := by
  rw [read, (cuts _).fits.2 _ _ _ (cut_eq ..), (cuts _).fits.2 _ _ _ (cut_eq ..)]
  exact (cuts _).fits.2 _ _ _ (cut_eq ..)

private lemma solo (x : Hall F.C (w.belt ◇ X)) :
    w.read l (s.solo x) = s.solo (stage l x) := by
  rw [read, (cuts _).solo _ _ (cut_eq ..), (cuts _).solo _ _ (cut_eq ..)]
  exact (cuts _).solo _ _ (cut_eq ..)

public lemma continuousRead :
    Continuous (w.read (s := s) (X := X) l) :=
  (cuts _).fits.1.comp ((cuts _).fits.1.comp (cuts _).fits.1)
end

section Height
open OAI.Analysis Filter

omit [OperatorBounds] [Stabilize.{1,1}] in
private lemma ratio (w : VariableWindows F) (X : Safe F.C.mood) :
    F.W.ratio (w.belt ◇ X).bulk (w.rackW ◇ X).bulk = w.board.P := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [w.stable] with i e
  change (w.board.P : ℝ) = ((rack w.N).toFrame.prod X).dim i /
    ((rack w.board.m).toFrame.prod X).dim i
  rw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (X.dim_pos _).ne',
    rack_dim, rack_dim, N, e, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

variable (σ : w.TestFamily) {x y : Hall F.C (w.belt ◇ X)}

private lemma stage_vol {a} (hx : Models a x) :
    ∑ p, vol (stage (σ p) x) = vol x * w.board.P := by
  obtain ⟨t,e⟩ := hx
  let f := (w.peer.prod (.refl X.toReg)).fits
  let t' := t.rescale f
  apply (algebraMap ℝ (OAI.Analysis.RealGerm F.C.ultra)).injective
  rw [← ratio w X]
  have e' : vol (t'.lat F.C) = algebraMap ℝ _ (vol x *
      F.W.ratio (w.belt ◇ X).bulk (w.rackW ◇ X).bulk) := by
    rw [TensorArrays.Tray.lat_rescale _ t, e, ← Zone.vol_toCell]
    exact Lat.vol_rescale f ((Cell.liftH_vol x.toCell).symm.trans (liftH_ht ..))
  rw [← e', ← raw_volume t' σ, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨u,g⟩ := out (σ p) (x := x) ⟨t,e⟩
  rw [g, ← Zone.vol_toCell, ← liftH_ht]
  exact Cell.liftH_vol (stage (σ p) x).toCell

private lemma stage_call {a b} (hx : Models a x) (hy : Models b y) (r : ℝ) :
    ∑ p, call (stage (σ p) x) (stage (σ p) y) r ≤ call x y r * w.board.P := by
  obtain ⟨t,e⟩ := hx
  obtain ⟨u,g⟩ := hy
  let f := (w.peer.prod (.refl X.toReg)).fits
  let t' := t.rescale f
  let u' := u.rescale f
  have eq : call (t'.lat F.C) (u'.lat F.C) r = algebraMap ℝ _ (call x y r * w.board.P) := by
    rw [TensorArrays.Tray.lat_rescale _ t, TensorArrays.Tray.lat_rescale _ u, e, g,
      ← Zone.call_toCell, ← ratio w X]
    exact Lat.call_rescale f ((Cell.liftH_call x.toCell y.toCell _).symm.trans (liftH_ht ..))
  apply (liftH_le (H := OAI.Analysis.RealGerm F.C.ultra)).mp
  rw [liftH_ht, liftH_ht, ← eq, map_sum]
  refine le_trans ?_ ((literal w X _ σ).bound t' u' r)
  refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
  obtain ⟨_,h⟩ := out (σ p) (x := x) ⟨t,e⟩
  obtain ⟨_,k⟩ := out (σ p) (x := y) ⟨u,g⟩
  rw [h, k, ← Zone.call_toCell, ← liftH_ht]
  exact Cell.liftH_call (stage (σ p) x).toCell (stage (σ p) y).toCell r

end Height

variable (σ : w.TestFamily)

private lemma check2 {P : s.P (w.belt ◇ X) → s.P (w.belt ◇ X) → Prop}
    (cl : IsClosed {z : s.P _ × s.P _ | P z.1 z.2})
    (h : ∀ (t : s.Tray) (x y : OldUnits (w.belt ◇ X ◇ t.reg)), P (s.bends t x.x) (s.bends t y.x))
    (x y) : P x y :=
  induction₂ cl (fun t =>
    dense_inked.induction_on₂ (cl.preimage
      ((iso_bends t).continuous.prodMap (iso_bends t).continuous)) (h t)) x y

private lemma volume (x : s.P (w.belt ◇ X)) :
    ∑ p, vol (w.read (σ p) x) = w.board.P * vol x := by
  refine check2 (P := fun x _ => ∑ p, vol (w.read (σ p) x) = w.board.P * vol x)
    (isClosed_eq (continuous_finsetSum _ fun p _ =>
      continuous_vol.comp ((continuousRead _).comp continuous_fst))
      (continuous_const.mul (continuous_vol.comp continuous_fst))) ?_ x x
  intro t x _
  simp_rw [bends, (bills_bends t).price_zero]
  rw [stage_vol σ x.models, mul_comm]

public lemma called (r : ℝ) (x y : s.P (w.belt ◇ X)) :
    ∑ p, call (w.read (σ p) x) (w.read (σ p) y) r ≤ call x y r * w.board.P := by
  refine check2 (P := fun x y => ∑ p, call (w.read (σ p) x) (w.read (σ p) y) r ≤
    call x y r * w.board.P) (isClosed_le (continuous_finsetSum _ fun p _ =>
    continuous_call_comp ((continuousRead _).comp continuous_fst)
      ((continuousRead _).comp continuous_snd) continuous_const)
    ((continuous_call_comp continuous_fst continuous_snd continuous_const).mul
      continuous_const)) ?_ x y
  intro t x y
  simp_rw [bends, (bills_bends t).call_eq]
  exact stage_call σ x.models y.models r

private lemma sends_le (p) (x y : s.P (w.belt ◇ X)) (r) (h : x ≤ shift y r) :
    w.read (σ p) x ≤ shift (w.read (σ p) y) r :=
  gap_le_zero.mp ((Finset.single_le_sum
    (f := fun q => call (w.read (σ q) y) (w.read (σ q) x) r)
    (fun _ _ => call_nonneg ..) (Finset.mem_univ p)).trans ((called σ _ _ _).trans
      (mul_nonpos_of_nonpos_of_nonneg (gap_le_zero.mpr h) (by positivity))))

public lemma flag : Flag (w.hodgeEstimate (s := s) (X := X) σ) where
  vol_sum := volume σ
  mono p x y h := by simpa using sends_le σ p x y 0 (by simpa using h)
  map_shift p x r := by
    refine le_antisymm (sends_le σ p _ x r le_rfl) ?_
    simpa using shift_mono_left r (sends_le σ p x (shift x r) (-r) (by simp))

public lemma choice (x : s.P (w.belt ◇ X)) : w.read l x = w.read (σ p) x := by
  refine check2 (P := fun x _ => w.read l x = w.read (σ p) x)
    (isClosed_eq ((continuousRead _).comp continuous_fst)
      ((continuousRead _).comp continuous_fst)) ?_ x x
  intro t x _
  rw [bends, bends]
  obtain ⟨a,_⟩ := x.models
  let b := a.rescale (w.peer.prod (.refl _)).fits
  obtain ⟨u,e⟩ := out l x.models
  obtain ⟨v,g⟩ := out (σ p) x.models
  exact congrArg _ (Zone.ext (e.symm.trans (((literal _ _ _ σ).choice b l u).trans g)))

private lemma mono (a : Notes w.belt X) {x} (h : Models a.stack x) :
    Antitone fun p => stage (σ p) x := by
  obtain ⟨t,_⟩ := id h
  have b := t.rescale (w.peer.prod (.refl _)).fits
  intro p q g
  obtain ⟨_,ep⟩ := out (σ p) h
  obtain ⟨_,eq⟩ := out (σ q) h
  change (stage (σ q) x).val ≤ (stage (σ p) x).val
  rw [← ep, ← eq]
  exact (literal _ _ _ σ).direct a b g

public lemma mono_bends (t : s.Tray) (a : Notes w.belt (X ◇ t.reg)) {x} (h : Models a.stack x) :
    Antitone (fun p => w.hodgeEstimate σ p (s.bends t x)) := by
  intro p q g
  dsimp only [hodgeEstimate]
  rw [bends, bends, (bills_bends t).le_iff]
  exact mono σ a h g

public lemma mono_solo (a : Notes w.belt X) {x} (h : Models a.stack x) :
    Antitone (fun p => w.hodgeEstimate σ p (s.solo x)) := by
  intro p q g
  dsimp only [hodgeEstimate]
  rw [solo, solo]
  exact (Whole.bills_solo ..).le_iff.mpr (mono σ a h g)

public lemma in_tune (t : s.Tray) (a : w.Pages (X ◇ t.reg).toFrame) {x y}
    (hx : Models (X := w.belt ◇ X ◇ t.reg) (fun i => a i (w.count i)) x)
    (hy : Models (X := w.board.Belt F ◇ X ◇ t.reg) (fun i => a i w.board.P) y) :
    w.read l (s.bends t x) = w.board.I p (s.bends t y) := by
  let l' := namesFixed w.board F p
  change _ = (fixed w.board F).read l' (s.bends t y)
  erw [bends, bends]
  obtain ⟨u,e⟩ := out l hx
  obtain ⟨v,g⟩ := out l' hy
  exact congrArg _ (Zone.ext (e.symm.trans ((TensorArrays.Tray.lat_congr _ u v (mute a l)).trans g)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariableWindows
