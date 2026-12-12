module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariableWindows
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BidiskMarksProof
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PaletteProof

/-!
# VariableWindows at presentation level

Freeze count in a schedule of presentations. Same input calls
and volumes and same innovative presentations in the limit.
See also OperatorBounds.Louver.JetFactorization (evacuating generally; here the output
register itself is unchanged).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariableWindows
open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice Circuit TensorArrays Filter

variable {ι : Type} {F : Pod ι}

@[expose] public def fixed (w : Board ι) (F : Pod ι) : VariableWindows F :=
  ⟨w, fun _ => w.P, fun _ => w.pos, .of_forall fun _ => rfl⟩

@[expose] public def namesFixed (w : Board ι) (F : Pod ι) : (fixed w F).TestFamily :=
  fun p => ⟨fun _ => p, .of_forall fun _ => rfl⟩

variable (w : VariableWindows F) (X : Frame ι)

public abbrev Pages := ∀ i r, Tablet (Fin (r * w.board.m i) × X i)

private def blank (Y : Type) [Fintype Y] [DecidableEq Y] : Tablet Y :=
  (Tablet.single (Gen.wire 0 (Option Y))).push _ (.of_right (rd_epi some (Option.some_injective Y)))

private lemma spread (a : ∀ i, Tablet (w.field i × X i)) :
    ∃ c : w.Pages X, a = (fun i => c i (w.count i)) := by
  refine ⟨fun i => Function.update (fun _ => blank _) (w.count i) (a i), ?_⟩
  simp

private lemma freeze (d : Bulk ι) :
    Palette.Switch F (fun _ => d) (fun n => .mk fun i => Fin (n * w.board.m i) × X i)
      w.count (fun _ => w.board.P) :=
  (paletteLaw F _ _).change _ _ w.stable

variable {w X} {d : Bulk ι}

private lemma carry (a : w.Pages X) (t : w.In X d (fun i => a i (w.count i))) :
    (fixed w.board F).In X d (fun i => a i w.board.P) := by
  exact (freeze w X d).tray (fun n i => a i n) t

variable [OperatorBounds]

private lemma carry_volume (a : w.Pages X) (t : w.In X d (fun i => a i (w.count i)))
    (s : (fixed w.board F).In X d (fun i => a i w.board.P)) :
    vol (t.lat F.C) = vol (s.lat F.C) := by
  exact (freeze w X d).volume (fun n i => a i n) t

private lemma carry_call (a b : w.Pages X)
    (t : w.In X d (fun i => a i (w.count i))) (u : w.In X d (fun i => b i (w.count i))) (r : ℝ) :
    call (t.lat F.C) (u.lat F.C) r =
      call ((carry a t).lat F.C) ((carry b u).lat F.C) r := by
  exact congrFun ((freeze w X d).calls (fun n i => a i n) (fun n i => b i n) t u) _

variable {p : w.Index}

omit [OperatorBounds] in
public lemma mute (a : w.Pages X) (l : w.Label p) :
    ∀ᶠ i in F.b.U, l.ip X i (a i (w.count i)) = Reel.ip w.board X p i (a i w.board.P) := by
  filter_upwards [w.stable, l.property] with i hi e
  suffices ∀ r (h : NeZero r) (n : Fin r), r = w.board.P → n.val = p.val →
      Reel.ip { w.board with P := r, pos := h } X n i (a i r) =
      Reel.ip w.board X p i (a i w.board.P) from
    this _ (w.pos _) _ hi e
  rintro _ _ n rfl e
  exact Fin.ext e ▸ rfl

omit [OperatorBounds] in
public lemma admits {a} (t : w.In X d a) (l : w.Label p) :
    w.Out X d (fun i => l.ip X i (a i)) :=
  ⟨t.clay, fun _ => InMat.top⟩

private lemma ip_lat (b : Board ι)
    {a} (t : (fixed b F).In X d a) (p : Fin b.P) :
    (admits t (namesFixed b F p)).lat F.C =
      Reel.apply b X F d p (t.lat F.C) := by
  let mid := (aisle p b.m).toFrame.prod X
  let u := t.push (Reel.Field b X) _ (Reel.turn_surj b X) (fun _ => InMat.top)
  let v := u.pull mid _ (blot_inj p b.m X) (fun _ => InMat.top)
  change (v.push (Reel.Target b X) _ (read_surj p b.m X) (fun _ => InMat.top)).lat F.C = _
  erw [TensorArrays.Tray.lat_push _ v _ _ _ (fun _ => InMat.top),
    TensorArrays.Tray.lat_pull _ u _ _ _ (fun _ => InMat.top), TensorArrays.Tray.lat_push _ t _ _ _ (fun _ => InMat.top)]
  rfl

private lemma replay (a : w.Pages X) (t : w.In X d (fun i => a i (w.count i))) (l : w.Label p) :
    (admits t l).lat F.C = Reel.apply w.board X F d p ((carry a t).lat F.C) := by
  erw [← ip_lat w.board]
  exact TensorArrays.Tray.lat_congr _ _ _ (mute a l)

public lemma raw_volume {a} (t : w.In X d a) (σ : w.TestFamily) :
    ∑ p, vol ((admits t (σ p)).lat F.C) = vol (t.lat F.C) := by
  obtain ⟨a,rfl⟩ := spread w X a
  simp_rw [replay a t]
  exact ((rawWindows w.board X F d).1 _).trans (carry_volume a t _).symm

public lemma literal (w : VariableWindows F) (X d) (σ : w.TestFamily) : w.Literal X d σ where
  apply t p := admits t (σ p)
  choice {a} t {p} l u := by
    obtain ⟨a,rfl⟩ := spread w X a
    exact (replay a t l).trans (replay a t (σ p)).symm
  direct a t := by
    obtain ⟨c,rfl⟩ : ∃ c : ∀ i r, Fin (r * w.board.m i) → Tablet (X i),
        a = fun i => c i (w.count i) :=
      ⟨fun i => Function.update (fun _ _ => blank _) (w.count i) (a i), by simp⟩
    simp_rw [replay (fun i r => strip (c i r)) t]
    exact (rawWindows w.board X F d).2.2 _ _
  bound {a b} t u r := by
    obtain ⟨a,rfl⟩ := spread w X a
    obtain ⟨b,rfl⟩ := spread w X b
    rw [carry_call a b t u r]
    simp_rw [replay a t, replay b u, call_eq_gap]
    exact (rawWindows w.board X F d).2.1 _ _ _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.VariableWindows
