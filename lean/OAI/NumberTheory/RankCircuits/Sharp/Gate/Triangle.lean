module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Separation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage Game

variable {K : Type} [Field K] {Ω : Type}

namespace Resolution

def det (s t : Trio ℝ) :=
  (s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)

variable {r : Resolution}

/-- Choose the second separating direction. -/
lemma pick {s : Trio ℝ} (h : s 2 + r.gap ≤ s 0) :
    ∃ j : Fin 3, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t : Trio ℝ, (a+b)*(t 2 + r.gap) ≤ a*t 0 + b*t 1 →
        r.gap^2 ≤ |det (s.shift j) t| := by
  have hg := r.gap_pos
  by_cases low : s 1 ≤ s 2
  · refine ⟨0,s 2 - s 1,s 0 - s 2,by cash,by cash,fun t e => ?_⟩
    change _ ≤ |(s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)|
    cash
  by_cases high : s 0 ≤ s 1
  · refine ⟨1,s 0 - s 2,s 1 - s 0,by cash,by cash,fun t e => ?_⟩
    change _ ≤ |(s 1 - s 0)*(t 1 - t 2) - (s 2 - s 0)*(t 0 - t 2)|
    cash
  refine ⟨2,s 0 - s 1,s 1 - s 2,by cash,by cash,fun t e => ?_⟩
  change _ ≤ |(s 2 - s 1)*(t 1 - t 2) - (s 0 - s 1)*(t 0 - t 2)|
  cash

/-- Two stencils with joint nondegeneracy. -/
structure Triangle (r : Resolution) where
  left : r.Stencil 0
  right : r.Stencil 1
  sep : r.gap^2 ≤ |det left.s right.s|

namespace Triangle

variable (t : r.Triangle)

def Fits (w : Watch K Ω) (x : Trio (Ω → K)) :=
  t.left.Near (2*r.eta) w x ∧ t.right.Near (2*r.eta) w x

lemma diff : t.left.l.axis ≠ t.right.l.axis := by
  rw [t.left.axis_eq, t.right.axis_eq]
  decide

lemma compat : t.left.l.Compatible t.right.l := .diff t.diff

lemma left_axis : t.left.l.axis ≠ spindle := by rw [t.left.axis_eq]; decide

lemma right_axis : t.right.l.axis ≠ spindle := by rw [t.right.axis_eq]; decide

end Triangle

/-- A term in the triangle decomposition. -/
structure Tile (r : Resolution) (K Ω : Type) [Field K] where
  t : r.Triangle
  x : Trio (Ω → K)
  int j : Integer (10^25*r.p) (x j)
  raw : Trio Cuts
  length_raw j : (raw j).length = 4

structure Tile.Sound (e : r.Tile K Ω) (w : Watch K Ω) (v : Ω → K) : Prop where
  read_raw j : w.Reads (e.raw j) v (e.x j)
  left : e.t.left.Near r.eta w e.x
  right : e.t.right.Near r.eta w e.x

lemma Tile.Sound.fits {e : r.Tile K Ω} {w v} (h : e.Sound w v) :
    e.t.Fits w e.x :=
  ⟨fun i => (h.left i).mono (by cash [r.eta_pos]),
    fun i => (h.right i).mono (by cash [r.eta_pos])⟩

def Stencil.shift {axis} (c : r.Stencil axis) (j : Fin 3) : r.Stencil axis :=
  { c with s := c.s.shift j, bound := fun _ => c.bound _ }

abbrev Index (r : Resolution) := r.RowIndex × r.RowIndex

lemma index_size : Fintype.card r.Index ≤ exp (2*10^11*r.p) := by
  rw [Fintype.card_prod]
  lcash [r.row_size]

variable (G : Game K) [G.Live]

/-- Separate the second coordinate. -/
lemma second {c : r.Row K G.Ω 0} (hc : c.Spec 1 0 (10^6*(10^11*r.p)) 2) :
    G.Get (10^18*r.p) (fun U => ∃ e : r.RowIndex → r.Tile K G.Ω,
      Total c.x (fun i => (e i).x) ∧
      ∀ w ∈ U, ∀ v, c.Sound w (fun _ => v) → r.Prepared 1 (w.e v) →
        ∀ i, (e i).Sound w v) := by
  have hr := r.big
  obtain ⟨k,a,b,ha,hb,pick⟩ := pick (r := r) (s := c.s) (by cash [hc.separation])
  refine (separate G r (by cash) (X := c.x.shift k)
    (fun j => (hc.int (k+j)).mono (by cash)) 1 ha hb).map ?_
  rintro U ⟨d,total,hd,h⟩
  let f := c.shift k
  let e (i : r.RowIndex) : r.Tile K G.Ω :=
    { t := ⟨f, (d i).toStencil, pick _ (hd i).separation⟩
      x := (d i).x
      int := fun j => ((hd i).int j).mono (by cash)
      raw := fun j => (c.cut (k+j)).thenDo ((d i).cut j)
      length_raw := by simp [Cuts.length,hc.length,(hd i).length] }

  refine ⟨e, fun w n p => (total w n p).trans (w.tri_shift n p c.x k), ?_⟩
  intro w hw v g prep i
  have h' := h w hw (fun j =>
    prep.take (g.read (k+j)) (c.over _) (by decide)) i
  refine ⟨fun j => (g.read (k+j)).chain (h'.read j),fun j => ?_,h'.near⟩
  have hl : c.l.axis ≠ 1 := by rw [c.axis_eq]; decide
  exact ⟨(h'.read j).mark ((d i).over j) hl (g.near (k+j)).lo,
    (h'.read j).mark ((d i).over j) (l := -c.l) hl (g.near (k+j)).hi⟩

/-- Decompose the triform on a small signal into terms,
each labelled by a separated triangle. -/
theorem decompose (r : Resolution) {v : G.Signal} (hv : Integer r.p v) :
    G.Get (r.p+1) (fun U => ∃ e : r.Index → r.Tile K G.Ω,
      Total (fun _ => v) (fun i => (e i).x) ∧
      ∀ w ∈ U, ∀ i, (e i).Sound w v) := by
  have hr := r.big
  refine ((G.prepare hv 0).both (G.prepare hv 1) (c := r.p+1+1) (by cash) (by cash)).bind le_rfl ?_
  rintro U ⟨p0,p1⟩
  refine (separate G r (q := 10^11*r.p) (by cash)
    (fun _ => hv.mono (by cash)) 0 zero_le_one (le_refl 0)).bind (by cash) ?_
  rintro V ⟨c,total,hc,s⟩
  refine (Get.batch (fun i => second G (hc i)) _ (by lcash [r.row_size])).map ?_

  intro W h sv su
  choose e t g using h
  exact ⟨fun i => e i.1 i.2, total.trans (Z := fun i j => (e i j).x) t,
    fun w hw i => g i.1 w hw v (s w (sv hw) (fun _ => p0 w (su hw)) i.1)
      (p1 w (su hw)) i.2⟩

/-! ## Reinforced tile cuts -/

def Stencil.cap {a} (c : r.Stencil a) (j) :=
  Cuts.box c.l (c.s j - 2*r.eta) (c.s j + 2*r.eta)

namespace Tile

/-- Cuts that enforce the slope bounds on both stencils. -/
def cut (e : r.Tile K Ω) (j) :=
  ((e.raw j).thenDo (e.t.left.cap j)).thenDo (e.t.right.cap j)

lemma length (e : r.Tile K Ω) (j) : (e.cut j).length = 6 := by
  simp [cut,Cuts.length,length_raw,Stencil.cap]

variable {e : r.Tile K Ω} {w : Watch K Ω}

lemma Sound.read {v} (h : e.Sound w v) (j) :
    w.Reads (e.cut j) v (e.x j) :=
  have a : r.eta < 2*r.eta := by cash [r.eta_pos]
  ((h.read_raw j).chain (v := e.t.left.cap j) ((h.left j).keep a)).chain
    (v := e.t.right.cap j) ((h.right j).keep a)

lemma fits {X Y : Trio (Ω → K)} (h : ∀ j, w.Reads (e.cut j) (X j) (Y j)) :
    e.t.Fits w Y := by
  have le (a : ℝ) : a - 2*r.eta ≤ a + 2*r.eta := by cash [r.eta_pos]
  have f j (p : w.R.Point) := (e.raw j).rate (p.loc (w.e (X j)))
  have g j p := (e.t.left.cap j).rate (f j p)
  constructor
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact ((f j p).box_lo p.pos.le (le _) _).box (mark_safe e.t.compat) _ _
    · exact ((f j p).box_hi p.pos.le (le _) _).box (mark_safe e.t.compat.neg) _ _
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact (g j p).box_lo p.pos.le (le _) _
    · exact (g j p).box_hi p.pos.le (le _) _

end Tile
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
