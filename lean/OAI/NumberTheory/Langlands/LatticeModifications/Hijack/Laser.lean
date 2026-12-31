module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.WritesPin

import all OAI.NumberTheory.Langlands.LatticeModifications.Pin.Illuminate

/-!
# Centralized spotlight

We need slightly stronger centering than the original `Spotting`.
This reuses the projection and exposure proof of `illuminate`. Here we
import its internal helpers for relating the stage to `play`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates Filter FieldSetup FieldSetup.Scope
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}

variable {D g : ℝ} {m : Micro} {u : ℝ} (f : FieldTrip X D g m u)

/-- Family of centered stages. -/
structure Laser (f : FieldTrip X D g m u) where
  beam : ℝ → Stage p (S.Idx (S.clock.reads f.i.1))
  step : StepOn beam (slit p)
  spot {v} : f.band.On p v →
    (beam v).Spot (Coil.ft p (f.band.shift p v) (q.tag f.i.1).z)
      ((f.signal X.center).M v) ∧
    Central (beam v) ((f.signal X.center).M v)
  turn {v t c d x} : f.band.On p v → Case f t c d x →
    (beam v).Turn ((f.signal x).M v) (f.band.cap * exp (-v))
      ((p : ℝ) ^ (f.band.shift p v) * d f.i) True


private lemma reflash {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {E B : Type} [DecidableEq B]
    (L : Projector ι n E B) (k : ℤ)
    (t : StringTag p) (r : L.s.UpperIdx) (w : Fr p ι)
    (x : Gauge n E (FrameC p))
    (hr : L.s.rank = 1) {y}
    (hx : deck y = deck (L.negative k w x (x * L.s.diag t.z))) :
    (L.expose k t r w x).Spot (Coil.ft p k t.z) y ∧ Central (L.expose k t r w x) y := by
  refine ⟨L.exposure k t r w x hr hx,?_⟩
  rw [L.negative_diag k hr,deck_iris _ _ _ ⟨_,Projector.alpha k t⟩] at hx
  unfold Projector.expose Central beam
  simp only [cell_lower]
  exact hx.le

lemma FieldTrip.zpos (hg : 0 < g) (i) : 0 < f.z i := by
  obtain ⟨a,ha,h⟩ := f.cone
  exact lt_trans (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) ha.1)
    (mul_pos f.pos hg)) (h.pos i)

lemma peg (ahead : q.Ahead) (hg : 0 < g) {t c d x} (h : Case f t c d x) :
    X.Peg f.i f.band.depth x (d f.i) True := by
  obtain ⟨a,ha,hz⟩ := f.cone
  have pos := (f.zpos hg f.i).trans_le (h.zle _)
  have hd : d f.i < f.band.depth := lt_of_mul_lt_mul_left
    ((mul_lt_mul_of_pos_right f.op.lt pos).trans_le (h.fit.trans h.reach)) f.op.lo_pos.le
  rw [f.depth] at hd ⊢
  exact ahead.peg ha (mul_pos f.pos hg).le hz (X.antitone_shell h.zle h.depth)
    pos hd (h.pitch _) (h.depth.2 _) (fun _ _ => h.exact _ _)

attribute [local instance] laneDec

lemma laser [HaveBridge] (ahead : q.Ahead) (hg : 0 < g) : Nonempty (Laser f) := by
  let r : S.Reading := fun _ => s
  let i := f.i
  let L := glasses q.shape r i.1
  let put k w := L.expose k (q.tag i.1) (q.shape.markCoord r i.1 i.2) w (X.frame i.1)
  let stages k v := put k (backdrop r X.center f.color i.1 f.j k v)
  refine ⟨⟨fun v => stages (f.band.shift p v) v, ?_, ?_, ?_⟩⟩
  · exact step_select (f.band.step_shift p) (g := stages)
      (fun k => (step ..).map (put k))
  · intro v ha
    have h := X.post i.1
    rw [tag_eq] at h
    exact reflash L _ _ _ _ _ (rank ..) (play_eq r rfl f.ord f.slot ha (X.pre _) h)
  · intro v t c d x ha hy
    obtain ⟨a,v',b,h,hv,e,hb,he⟩ := peg f ahead hg hy
    obtain ⟨w,hg,h₁,h₂⟩ := h.pivot
    rw [tag_eq] at h₂
    rw [e]
    exact L.expose_turn _ _ _ _ _ (rank ..) (play_eq r hy.label f.ord f.slot ha h₁ h₂)
        hg (cap_bound f.op ha) hv hb he

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
