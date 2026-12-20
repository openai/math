module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Vessel
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Drift
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Window

/-!
# Heating: center the windows

At each time t, identify the band on (a, b) with the window in the free
bar at the very deep interval (B/2+a+t, B/2+b+t), by rolling. The varying
marks with t define the stage with motion; comparing their time shifts
reduces to ordinary HX functoriality of trim maps between windows.

-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

variable {P : Cold H D}

structure Stamp (P : Cold H D) (w : Window X) (d : ℝ) where
  mark : D.Mark (Band X d)
  l : P.Link w.cell ⟨_, mark⟩
  put (x) : l.pin (w.put x) = q X d x
  den : w.den = left X d

variable {w : Window X} {z : Window Y}

def stamp (P : Cold H D) (hx : Bar B X) (hw : w.den = left X d) : Stamp P w d := by
  let f := w.entrance (o := here)
  have ke : Realize.sg (left X d) = f.ker := by
    rw [← hw]
    exact SetLike.ext (fun x => (w.put_zero x).symm)
  let e : Band X d ≃+ w.cell.El here :=
    (QuotientAddGroup.quotientAddEquivOfEq ke).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f w.onto)
  have h : w.cell.dim ≼ 1 := by
    rw [w.cell_dim, hw]
    exact small_prefix hx d
  exact ⟨((P.obj _ h).transport e.symm).mark,
    ⟨h, (P.obj _ h).transportIso e.symm⟩, fun x => e.symm_apply_apply (q X d x), hw⟩

theorem Stamp.sg (S : Stamp P w d) (U) :
    bandCut X d U = (S.l.cut (w.push U)).sg := by
  ext y
  obtain ⟨y, rfl⟩ := S.l.pin.surjective y
  rw [bandCut, AddSubgroup.mem_map, Stage.Obj.Cut.mem_sg, S.l.mem_cut, w.mem_push]
  simp [← S.put]

theorem Stamp.reads (S : Stamp P w d) : Reads S.mark where
  adm U := by rw [S.sg]; exact (S.l.cut (w.push U)).adm
  weight U := by rw [S.sg, ← congrArg U.leak S.den, ← w.push_dim]; exact S.l.st_len (w.push U)
  lifts V hv := by
    obtain ⟨U, e⟩ := S.l.cut_surj ⟨V, hv⟩
    exact ⟨w.pull U, by rw [S.sg, w.push_pull, e]⟩

theorem Stamp.trim {r} (S : Stamp P w d) (T : Stamp P z r)
    (f : X ⟶ₕ Y) (ha : z.a ≤ w.a) (hb : z.b ≤ w.b) (hz : 0 ≤ z.a) :
    ∃ g, Stage.Obj.IsHom (C := D) ⟨_, S.mark⟩ ⟨_, T.mark⟩ g ∧
      ∀ x, g (q X d x) = q Y r ((f x).roll (w.a-z.a)) := by
  obtain ⟨g, h⟩ := w.trim z f ha hb hz
  refine ⟨_, (S.l.map T.l g).isHom, fun x => ?_⟩
  rw [← S.put, S.l.map_pin, h, T.put]

-- Descent through the common-stage construction.
def drifting (m : ℝ → D.Mark (Band X d)) (h : ∀ t, Reads (m t)) :
    D.drift.Mark (Band X d) :=
  ⟨m, fun V hv t s => by
    obtain ⟨U, rfl⟩ := (h t).lifts V (hv t)
    exact ((h t).weight U).unique ((h s).weight U)⟩

theorem reads_drifting (m : ℝ → D.Mark (Band X d)) (h : ∀ t, Reads (m t)) :
    Reads (drifting m h) where
  adm U t := (h t).adm U
  weight U := (h 0).weight U
  lifts V hv := (h 0).lifts V (hv 0)

variable (P) (hB : Deep B)

def center (B : G.R) (s : ℝ) := B / 2 + G.ofReal s
def mid (B : G.R) (X : H.Obj) (a b t : ℝ) : Window X :=
  ⟨center B (a+t), center B (b+t)⟩

theorem center_le (B : G.R) : Monotone (center B) :=
  fun _ _ h => add_le_add_right ((St.cast_le ..).mpr h) _

include hB in
open St in
theorem bounds (s) : 0 ≤ center B s ∧ center B s ≤ B := by
  unfold center
  trop [hB.pos, hB.large]

theorem center_sub (B : G.R) (s t) :
    center B s - center B t = G.ofReal (s - t) := by
  rw [St.cast_sub]
  exact add_sub_add_left_eq_sub ..

include hB in
theorem middle_den (hx : Bar B X) (a b t : ℝ) : (mid B X a b t).den = left X (b-a) := by
  change (X.rollIm (center B (b+t))).back (center B (a+t)) = _
  rw [back_rollIm hx (bounds hB _).1 (bounds hB _).2, center_sub, add_sub_add_right_eq_sub, left]

def middle (hB : Deep B) (hx : Bar B X) (a b t : ℝ) : Stamp P (mid B X a b t) (b-a) :=
  stamp P hx (middle_den hB hx ..)

include P hB in
public theorem vessel : Nonempty (Vessel H B (Drift.motion D)) := by
  refine ⟨⟨hB, fun h a b => drifting _ (fun t => (middle P hB h a b t).reads),
    fun _ _ _ => reads_drifting .., ?_⟩⟩
  intro X Y h k f s a b c d ha hb
  have step (t) : ∃ g, Stage.Obj.IsHom (C := D)
      ⟨_, (middle P hB h a b (t+s)).mark⟩ ⟨_, (middle P hB k c d t).mark⟩ g ∧
      ∀ x, g (q X (b-a) x) = q Y (d-c) ((f x).roll (G.ofReal (a+s-c))) := by
    have e : (mid B X a b (t+s)).a - (mid B Y c d t).a = G.ofReal (a+s-c) := by
      rw [mid, mid, center_sub]
      congr 1
      abel
    rw [← e]
    apply Stamp.trim
    · exact center_le B (show c+t ≤ a+(t+s) by linarith)
    · exact center_le B (show d+t ≤ b+(t+s) by linarith)
    · exact (bounds hB _).1
  obtain ⟨g, _, e⟩ := step 0
  refine ⟨g, fun t => ?_, e⟩
  obtain ⟨g', hg', e'⟩ := step t
  have eq : g = g' := funext <| (q_surj X (b-a)).forall.mpr (fun x => (e x).trans (e' x).symm)
  exact eq.symm ▸ hg'

end OAI.NumberTheory.ShaFiniteness.RC.Heating
