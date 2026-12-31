module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Chamber
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Fit
public import OAI.NumberTheory.Langlands.Panel.PanelBundle
public import OAI.NumberTheory.Langlands.Panel.PanelRescale
public import OAI.NumberTheory.Langlands.LayoutSplit

/-!
# Layouts in a view

To arguments using chambers: often the markers on a given line
actually name the packed summands of a presentation. In this situation
the realization in the panel is compatible with marker assembly,
as each padded marker is equal to the visible one.

`Lane`: the view is such a realization. No normalization assumed.
`focusAt`: normalizing lengths at the object in view.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

variable {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
  {rate : ℝ}
variable {X S : GradeSys} {G : Type} {H : ℝ} {M : Signals Ω X}
  {L : Lens X S G H} {w : PosReal} {B : Shares}

section

variable {P : Panel Ω C D} {o : C}

/-- A line realized by a layout. The packing is an actual morphism and
is a monomorphism on each summand. We specify sizes both before and
after packing. -/
structure View.Lane (V : View P M L w o) (m : Line G H B) (T : Layout o B) : Prop where
  graph : ∃ f : Mor T.obj o, T.pack = f.asRel
  block (j : B) : rk (T.split.block j) = len C o * B.wt j
  image (j : B) : rk (T.pack.push (T.split.block j)) = len C o * B.wt j
  spot (j : B) : V.showCut (L.spot (m.mark j) w) = P.J.sub (T.pack.push (T.split.block j))

end

section

variable {P : Panel Ω C D} {o : C} (V : View P M L w o) (k : ℝ) (hk : 0 < k)

/-- Change length normalization at fixed rate. -/
def View.rescale : View (P.rescale k hk) M L w o where
  showCut := {
    toBoundedLatticeHom := V.showCut.toBoundedLatticeHom
    scale := k * V.showCut.scale
    scale_nonneg := mul_nonneg hk.le V.showCut.scale_nonneg
    rk_apply' x := by
      change k * rk (V.showCut x) = _
      rw [V.showCut.rk_apply, mul_assoc]
  }
  scale := congrArg (k * ·) V.scale
  slice hx := (V.slice hx).trans (P.slice_rescale ..).symm
  gate := V.gate

variable {V}

theorem View.Lane.rescale {m : Line G H B} {T : Layout o B} (h : V.Lane m T) :
    (V.rescale k hk).Lane m T where
  graph := h.graph
  block j := (congrArg (k * ·) (h.block j)).trans (mul_assoc ..).symm
  image j := (congrArg (k * ·) (h.image j)).trans (mul_assoc ..).symm
  spot := h.spot

end

section

variable [LengthComplete D]

/-- Panel sparsity, including after length rescaling. -/
def AlwaysSparse [Finite Ω] (P : Panel Ω C D) : Prop :=
  P.Sparse ∧ ∀ k hk, (P.rescale k hk).Sparse

variable [LengthComplete C] (P : Panel Ω C D)
  (o : C) (h : 0 < len C o) (r : P.rate = rate)

/-- Normalize length focusing at the object in view. -/
@[implicit_reducible]
def focusAt : Panel.Normal Ω rate where
  C := C.rescale _ (inv_pos.mpr h)
  D := D.rescale _ (inv_pos.mpr h)
  panel := P.rescale _ _
  X := o
  len_X := inv_mul_cancel₀ h.ne'
  rate_eq := r

variable {P o}

theorem AlwaysSparse.focusAt_sparse [Finite Ω] (hp : AlwaysSparse P) :
    (focusAt P o h r).panel.Sparse :=
  hp.2 _ (inv_pos.mpr h)

def View.focusAt (V : View P M L w o) :
    View (focusAt P o h r).panel M L w (focusAt P o h r).X :=
  V.rescale _ (inv_pos.mpr h)

theorem View.Lane.focusAt {V : View P M L w o} {m : Line G H B} {T : Layout o B}
    (ht : V.Lane m T) : (V.focusAt h r).Lane m T :=
  ht.rescale _ (inv_pos.mpr h)

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
