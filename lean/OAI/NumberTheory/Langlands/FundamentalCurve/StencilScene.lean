module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskMerge

/-!
# Scene conversion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Global Via Forms Stencil Filter Topology

variable {k : Type} [Field k] [Points k]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}

namespace Global.Room

variable {R : CommAlgCat.{0} k} {d : Deco R} {X : Room d}

def Cell.entry (c : X.Cell ι n) (i : ι) : Option (Fin n) → X.DL c.f c.full
  | none => c.x i
  | some j => c.y i j

namespace Scene

variable {z : Col ι d.O} (p : X.Scene z n)

def entry (e : Slot ι n p.pieces) : X.P := (p.cell e.1).entry e.2.1 e.2.2

lemma cost_entry (q : X.P → ℝ) : p.cost q = ∑ e, q (p.entry e) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_option]
  rfl

def Flat (ε : ℝ) : Prop := ∀ t i j, Stencil.Flat ((p.cell t).b i j) ε

end Scene
end Global.Room

namespace Forms.Desk

open Sites

variable [RatPSD.StepAction] {X : Desk k} [X.Working] {z : Col ι X.d.O}

lemma scene_stencil (p : X.room.Scene z n) :
    ∃ (s : Stencil X.d ι n p.pieces) (h : s.Covers X.inc),
      s.Show z ∧ ∀ e, Tendsto (fun l => X.q.of (h.seq e l)) atTop (𝓝 (p.entry e)) := by
  choose y hy using fun t i j =>
    (X.raw.patch _ _).exists_symbol ((p.cell t).entry i j)
  let s : Stencil X.d ι n p.pieces :=
    ⟨_,p.cover,fun t => ⟨y t,(p.cell t).b,(p.cell t).bound⟩⟩
  refine ⟨s, fun t => (p.cell t).full, ⟨p.u,fun t => PiLp.ext fun i => (p.shows t i).trans ?_⟩,
    fun e => (hy e.1 e.2.1 e.2.2).lim⟩
  have hx j : Symbol.realize (y t i j) = X.room.rawL _ _ ((p.cell t).entry i j) :=
    ((X.raw.patch _ _).sends _ _ (hy t i j)).symm
  change _ = Symbol.realize (y t i none) +
    ∑ j, (Patch X.d _).act ((p.cell t).b i j) (Symbol.realize (y t i (some j)))
  simp only [hx,Room.Cell.entry]

variable {s : Stencil X.d ι n m}

private def Casts (h : s.Covers X.inc) : Prop :=
  ∀ t i j, ∃ x : X.room.DL (s.x t) (h t),
    (X.board.patch (s.x t) (h t)).Represents ((s.page t).sym i j) x.val

private lemma builds (showing : s.Show z) {ε : ℝ} {P}
    (hp : s.Profile X.probe ε P) (hc : Casts hp.covers)
    (pos : 0 < m) (le : m ≤ n) :
    ∃ p : X.room.Scene z n, p.Flat ε ∧ Tendsto (hp.covers.charge X.q) atTop (𝓝 p.price) := by
  obtain ⟨u,h⟩ := showing
  choose w hw using hc
  let p : X.room.Scene z n := {
    u := u
    pieces := m
    pos := pos
    le := le
    cell t := {
      f := s.x t
      full := hp.covers t
      x i := w t i none
      y i j := w t i (some j)
      b := (s.page t).ink
      bound := (s.page t).bound }
    cover := s.span
    shows := by
      intro t i
      have hx j : X.room.rawL _ _ (w t i j) = Symbol.realize ((s.page t).sym i j) :=
        (X.raw.patch _ _).sends _ _ (hw t i j)
      change _ = X.room.rawL _ _ (w t i none) +
        ∑ j, (Patch X.d _).act ((s.page t).ink i j) (X.room.rawL _ _ (w t i (some j)))
      simp only [hx]
      exact congrArg (fun a => a i) (h t) }
  refine ⟨p,hp.flat,?_⟩
  have lim (e : Slot ι n m) : Tendsto (fun l => X.q.of (hp.covers.seq e l)) atTop
      (𝓝 (p.entry e)) := by
    rcases e with ⟨t,i,_|j⟩
    · exact (hw t i none).lim
    · exact (hw t i (some j)).lim
  rw [Room.Scene.price,p.cost_entry]
  exact tendsto_finsetSum _ (fun e _ => ((lim e).norm.pow 2).congr fun _ => X.q.norm_of_sq _)

variable [X.Geared] [Points.HeightAPI k] [Points.AccessAPI k] [HaveComponent k] [ClockRead k]

omit [DecidableEq ι] in
private lemma casts (h : s.Covers X.inc) :
    ∀ᶠ c in X.fuse ∅, ∀ h' : (s.map (X.fold_maps c.good).ok).Covers X.inc, Casts h' := by
  filter_upwards [eventually_all.mpr fun t => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_countable_forall.mpr fun l =>
      (X.patch _ (h t)).fuse_on ∅ ((s.page t).sym i j l)]
    with c H h' t i j
  let p := s.map (X.fold_maps c.good).ok
  let a := (p.page t).sym i j
  obtain ⟨x,hx⟩ := (X.patch _ (h' t)).symbol_lim a
  have hr : (X.board.patch _ (h' t)).Represents a x :=
    ⟨⟨_,⟨c.J,rfl⟩,fun l => H t i j l (X.patch _ (h' t)) _ (toAway_awayMap _ (s.x t))⟩,
      a.isSymbol.pb,hx⟩
  exact ⟨⟨x,hr.mem⟩,hr⟩

variable [HaveOmega k]

lemma stencil_scene (hz : X.invariant z) (showing : s.Show z) {ε : ℝ} {P}
    (hp : s.Profile X.probe ε P)
    (pos : 0 < m) (le : m ≤ n) :
    ∃ (p : X.room.Scene z n) (w : ℕ → ℝ),
      p.Flat ε ∧ P w ∧ Tendsto w atTop (𝓝 p.price) := by
  obtain ⟨c,hc⟩ := (casts hp.covers).exists
  have ok := (X.fold_maps c.good).ok
  have hs := (showing.map ok).change (hz.fixed ok (X.matched_fold _))
  have h := hp.push ok (roll_of_through X.rat X.rat (X.through_fold c.good) (fun _ => rfl))
  obtain ⟨p,hp,lim⟩ := builds hs h (hc _) pos le
  exact ⟨_,_,hp,h.paid,lim⟩

end Forms.Desk
end OAI.NumberTheory.Langlands.FundamentalCurve
