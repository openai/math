module

public import OAI.NumberTheory.Langlands.IsSolarOps
public import OAI.NumberTheory.Langlands.PrismSandwich

/-!
# Postcomposition of a prism with a solar map
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o : X} {p : Y} {f : X → Y}

namespace IsSolar

variable (h : IsSolar o p f) {w : PosReal}

include h

def win (x : BTWin o w) : BTWin p w :=
  ⟨⟨f x.val.val, h.base.ge.trans (h.monotone x.val.lower),
    (h.monotone x.val.upper).trans (h.map_shift_base _).le⟩⟩

@[simp] lemma val_val_win (x : BTWin o w) : (h.win x).val.val = f x.val.val := rfl

lemma monotone_win : Monotone (h.win (w := w)) :=
  fun _ _ hxy => BTWin.le_def.mpr (h.monotone (BTWin.le_def.mp hxy))

@[simp] lemma rk_win (x : BTWin o w) : rk (h.win x) = rk x := by
  apply mul_left_cancel₀ w.property.ne'
  rw [BTWin.len_eq, BTWin.len_eq, val_val_win, h.rk_sub]

lemma win_clip (x : X) :
    h.win (BTWin.clip o w x) = BTWin.clip p w (f x) := by
  apply BTWin.ext
  have e z : f (z ⊔ o) = f z ⊔ p := by simpa only [shift_zero] using h.map_sup_base z 0
  rw [val_val_win, BTWin.val_val_clip, BTWin.val_val_clip, e, h.map_inf_base]


lemma win_layer (a : ℝ) (v : PosReal) (x : BTWin o w) :
    h.win (BTWin.layer a v x) = BTWin.layer a v (h.win x) := by
  rw [BTWin.layer, BTWin.layer, win_clip, val_val_win, h.map_shift]

end IsSolar

namespace Prism

variable {L : Type*} [CompleteLattice L] [Ranked L]
  (R : Prism L o) (h : IsSolar o p f)

/-- Postcomposition, compatible with specialization via `Sends.post`. -/
def post : Prism L p where
  rect w u := h.win (R.rect w u)
  rect_mono w := h.monotone_win.comp (R.rect_mono w)
  rk_rect _ _ := by rw [h.rk_win, rk_rect]
  layer_rect k u := by rw [← h.win_layer, R.layer_rect k]
  mass := h.mass.trans R.mass

lemma rect_post (w : PosReal) (u : L) :
    (R.post h).rect w u = h.win (R.rect w u) := rfl

lemma strip_post (a b : ℝ) (u : L) :
    (R.post h).strip a b u = f (R.strip a b u) := by
  rw [strip, strip]
  split
  · rw [rect_post, h.val_val_win, h.map_shift]
  · exact (h.map_shift_base _).symm

lemma Sandwich.post {R : Prism L o} {F : Score L} {x : X}
    (hx : R.Sandwich F x) :
    (R.post h).Sandwich F (f x) := by
  constructor
  · intro a b hab
    rw [strip_post, ← h.map_sup_base]
    exact h.monotone (hx.lo hab)
  · intro a b hab
    rw [strip_post, ← h.map_sup_base, ← h.map_inf_base]
    exact h.monotone (hx.hi hab)

lemma Sends.post [RankCC X] {R : Prism L o} {F : Score L} {x : X}
    (hx : R.Sends F x) :
    (R.post h).Sends F (f x) :=
  (hx.sandwich.post h).sends

end OAI.NumberTheory.Langlands.Prism
