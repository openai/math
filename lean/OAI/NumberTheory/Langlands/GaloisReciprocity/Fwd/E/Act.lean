module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Realized
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Sensor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-! Cues indeed display cast markers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {y : f.State} {v : Visit y} {n : ℕ}

/-- Uniform law through split panes. -/
private lemma law_draw {S : Static} {ι : Type} [Fintype ι] {A}
    (X : Scene S ι) (s : X.Sound) (rk : X.rank = 1)
    (d : ι → S.Flag A) (p : S.Flag A) (h : ∀ i, (d i).law = p.law) :
    (X.draw d).law = p.law := by
  have e : (X.draw d).law = (X.play p).law := by
    rw [s.law_eq, s.law_eq (X.play p)]
    simp [s.res_draw, h]
  simpa [rk] using e

open ProbabilityTheory

lemma Station.State.law_read {e : Station P} (y : e.State) (h : e.Healthy)
    (b r) (w : Sensor (Fin n)) :
    (y.kit.read b r w).law = gaussianReal 0 1 := by
  rw [Instrument.read, Rack.law_run, pivot, h.valid.law_tag]
  have := h.nt
  change gaussianReal 0 (pole e.W b ^ 2 * Real.log (Nat.card e.W)).toNNReal = _
  rw [← sq_abs, abs_pole, temp_sq_mul, Real.toNNReal_one]

lemma Visit.star (u : f.Healthy) (h : v.Good) (b r) (w : Sensor (Fin n)) :
    Star U (v.cal.reading b r w) := by
  filter_upwards [show ∀ᶠ i in U.f, _ from h, u.ok] with i hi ui
  have l := (y i).law_read ui b 0 w
  exact (law_draw (v.stage i).toScene hi.1 hi.2
    (fun j => (y i).kit.read b (r ⟨i,j⟩) w) _
    (fun _ => ((y i).law_read ui ..).trans l.symm)).trans l

namespace Cue

variable {q : Cue y} {w : Sensor (Fin n)}

def row (q : Cue y) (v : Visit y) (a : v.Addr) : v.cal.Row :=
  fun z => if q.k then v.row q.b a z else 0

lemma sound_eq (q : Cue y) (v : Visit y) (a : v.Addr) :
    q.sound v a = q.read v (q.row v a) := rfl

lemma Etched.read (e : q.Etched w) (hv : v.Good) (r) :
    ∀ᶠ i in U.f, q.read v r i = v.copy (v.cal.reading q.b r w) i := by
  filter_upwards [show ∀ᶠ i in U.f, _ from e, show ∀ᶠ i in U.f, _ from hv] with i hi good
  obtain ⟨h,tag⟩ := hi
  rw [Cue.read, Visit.copy, Station.State.printBig, dite_eq_left h, ← good.1.route_const]
  change _ = (v.stage i).route _ ((v.stage i).draw _)
  rw [good.1.route_draw]
  exact congrArg _ (funext fun j => tag _)

lemma Etched.star (e : q.Etched w) (u : f.Healthy) (hv : v.Good) (r) :
    Star U (q.read v r) := by
  have g := v.copy_star (Visit.star u hv q.b r w)
  filter_upwards [g, e.read hv r] with i hi eq
  rw [eq]
  exact hi

end Cue

namespace Cast

variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] (c : Cast v n M)

include c in
lemma good : v.Good := by
  exact c.valid.eventually.mono fun _ hi => ⟨hi.sound, hi.rank⟩

lemma hit_zero (b : Ori) : c.book.Hit b (fun _ => 0) 0 := by
  refine ⟨_, tendsto_const_nhds, .of_forall fun z => ⟨fun _ => 0, ?_, ?_⟩⟩
  · intro j
    refine ⟨v.modest_zero _, ?_⟩
    cases b <;> simp [Physics.orient]
  · simp [Instrument.red]

lemma hit_row (q : Cue y) {a m} (g : c.Focus a m) :
    c.book.Hit q.b (q.row v a) (if q.k then m else 0) := by
  unfold Cue.row
  cases q.k
  · exact c.hit_zero _
  · exact g q.b

lemma sounds (u : f.Healthy) {q : Cue y} {w : Sensor (Fin n)} (e : q.Etched w)
    {a m} (g : c.Focus a m) :
    c.tell (q.sound v a) (c.engine.line q.b (if q.k then m else 0) (w.vec q.b)) := by
  rw [Cue.sound_eq]
  exact ⟨e.star u c.good _, _, c.exhibit.line (c.hit_row q g) w, e.read c.good _⟩

end Cast

namespace Farm

variable (y : f.State) (b : Ori) (k : Bool)

lemma pad_etched (hn : 2 ≤ n) {x : VecN n} (hx : x ≠ 0) :
    ∃ w : Sensor (Fin n), w.vec b = x ∧ (pad y n b k x).Etched w := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have g := Sensor.exists_vec b hx
  refine ⟨_,g.choose_spec,?_⟩
  filter_upwards [f.fits n] with i hi
  exact ⟨hi, fun _ => by simp [pad, hi, g]⟩

lemma knob_etched [Noise.Thermal] (l : Fin n) (z) :
    (knob y b k l z).Etched (Sensor.dial l b z) := by
  filter_upwards [f.fits n] with i hi
  refine ⟨hi,fun _ => ?_⟩
  simp only [knob, dite_eq_left (l.isLt.trans_le hi)]
  exact ((y i).kit.run_read ((y i).kit.eye_dial_select (Fin.castLEEmb hi) l b z) ..).symm

end Farm

theorem acting [Theater] [Noise.Thermal] : Acting where
  plays u y := {
    pad := by
      intro n hn b k x hx
      obtain ⟨w,-,e⟩ := Farm.pad_etched y b k hn hx
      exact ⟨_,hn,w,e⟩
    knob := fun b k l z =>
      ⟨l+2, by omega, _, Farm.knob_etched y b k (⟨l, by omega⟩ : Fin (l+2)) z⟩
    sound := by
      rintro q ⟨_,_,_,e⟩ v hv a
      rw [Cue.sound_eq]
      exact e.star u hv _
    charts := by
      intro _ _ _ _ _ _ _ c
      exact Theater.many (c.realized u)
    single := by
      intro _ _ _ _ _ c _ _ _
      exact (c.realized u).single _ _
    pad_focus := by
      intro v n M _ _ c a m g hn b k x hx
      obtain ⟨w,eq,e⟩ := Farm.pad_etched y b k hn hx
      conv_rhs => rw [← eq]
      exact c.sounds u e g
    knob_focus := by
      intro v n M _ _ c a m g b k l z hz
      rw [← Sensor.vec_dial l b hz]
      exact c.sounds u (Farm.knob_etched y b k l z) g }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
