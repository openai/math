/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Projector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Radial prefix projectors, unbundled.
`P y` is the projector through frequency y. -/
abbrev RadialView (X : C.Obj) := ℝˢ → (X ⟶ₕ X)

namespace RadialView
variable {X Y : C.Obj}

/-- Interval projector (for l≤r). -/
def slice (P : RadialView X) (l r : ℝˢ) : X ⟶ₕ X := P r - P l

def prod (P : RadialView X) (Q : RadialView Y) : RadialView (X ×ₕ Y) :=
  fun y => (P y).prod (Q y)

@[legal] theorem legal_slice : Legal (@slice G kx C) := by unfold slice; legal
@[legal] theorem legal_prod : Legal (@prod G kx C) := by unfold prod; legal

structure On (P : RadialView X) (a b : ℝˢ) : Prop where
  legal : Legal P
  comp (x y : ℝˢ) : (P x).comp (P y) = P (min x y)
  left : P a = 0
  right : P b = Hom.id X

namespace On
variable {P : RadialView X} {Q : RadialView Y} {a b l r : ℝˢ} {s : Obs G}

theorem comp_apply (h : P.On a b) (x y : ℝˢ) (z : X.El s) :
    P x (P y z) = P (min x y) z := by simpa using Hom.congr (h.comp x y) z

theorem proj (h : P.On a b) (x : ℝˢ) : (P x).Projector := by
  simpa [Hom.Projector] using h.comp x x

theorem of_le (h : P.On a b) (e : l ≤ a) : P l = 0 := by
  ext z; simpa [h.left,min_eq_left e] using (h.comp_apply l a z).symm

theorem of_ge (h : P.On a b) (e : b ≤ r) : P r = Hom.id X := by
  simpa [h.right,min_eq_right e] using h.comp r b

theorem prod (h : P.On a b) (g : Q.On a b) : (P.prod Q).On a b := by
  have := h.legal; have := g.legal
  refine ⟨by legal, ?_, ?_, ?_⟩
  · intro x y; ext <;> simp [RadialView.prod,h.comp_apply,g.comp_apply]
  · ext <;> simp [RadialView.prod,h.left,g.left]
  · ext <;> simp [RadialView.prod,h.right,g.right]

theorem comm (h : P.On a b) (x y : ℝˢ) : (P x).comp (P y) = (P y).comp (P x) := by
  rw [h.comp,h.comp,min_comm]

theorem prefix_slice (h : P.On a b) (x l r : ℝˢ) :
    (P x).comp (P.slice l r) = P.slice (min x l) (min x r) := by
  ext; simp [slice,h.comp_apply]

theorem comm_slice (h : P.On a b) (x l r : ℝˢ) :
    (P x).comp (P.slice l r) = (P.slice l r).comp (P x) := by
  ext; simp [slice,h.comp_apply,min_comm x]

theorem slice_proj (h : P.On a b) (e : l ≤ r) :
    (P.slice l r).Projector := by
  unfold Hom.Projector; ext; simp [slice,h.comp_apply,min_eq_left e,min_eq_right e]

theorem split_left (h : P.On a b) {m : ℝˢ} (e : l ≤ m) (f : m ≤ r) :
    (P m).comp (P.slice l r) = P.slice l m := by
  rw [h.prefix_slice,min_eq_right e,min_eq_left f]

theorem split_right (h : P.On a b) {m : ℝˢ} (e : l ≤ m) (f : m ≤ r) :
    (Hom.id X - P m).comp (P.slice l r) = P.slice m r := by
  ext z
  simp [slice,h.comp_apply,min_eq_right e,min_eq_left f]

theorem slice_left (h : P.On a b) (x : ℝˢ) : P.slice a x = P x := by
  simp [slice,h.left]

theorem slice_all (h : P.On a b) : P.slice a b = Hom.id X := by
  rw [h.slice_left,h.right]

theorem prefix_before (h : P.On a b) {x : ℝˢ} (e : x ≤ l) (f : x ≤ r) :
    (P x).comp (P.slice l r) = 0 := by
  rw [h.prefix_slice,min_eq_left e,min_eq_left f,slice,sub_self]

theorem prefix_after (h : P.On a b) {x : ℝˢ} (e : l ≤ x) (f : r ≤ x) :
    (P x).comp (P.slice l r) = P.slice l r := by
  rw [h.prefix_slice,min_eq_right e,min_eq_right f]

theorem range_slice (h : P.On a b) (e : l ≤ r) :
    (P.slice l r).range = (P l).ker ⊓ (P r).range := by
  ext z
  rw [(h.slice_proj e).mem_range,Obj.Sub.mem_inf,Hom.mem_ker,(h.proj _).mem_range]
  constructor
  · intro hz
    exact ⟨by simpa [hz] using Hom.congr (h.prefix_before le_rfl e) z,
      by simpa [hz] using Hom.congr (h.prefix_after e le_rfl) z⟩
  · rintro ⟨zl,zr⟩
    simp [slice,zl,zr]

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
