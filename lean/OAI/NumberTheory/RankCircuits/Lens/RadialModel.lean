/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.BarModel
public import OAI.NumberTheory.RankCircuits.Lens.Radial
public import OAI.NumberTheory.RankCircuits.Lens.Cell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}
variable {s : Slot} {P : RadialView X} {E : RadialView Y}

/-- Reduction compatible with radial projections. -/
structure RadialModel (B : G.R) (R : X.Sub → Y.Sub)
    (s : Slot) (P : RadialView X) (E : RadialView Y) : Prop extends BarModel B R where
  cold : P.On s.a s.b
  hot : E.On s.a s.b
  slice (x y : ℝˢ) (U : X.Sub) : (E.slice x y).image (R U) ≤ R ((P.slice x y).image U)
  compl (x y : ℝˢ) (U : X.Sub) :
    (Hom.id Y - E.slice x y).image (R U) ≤ R ((Hom.id X - P.slice x y).image U)

namespace RadialModel
variable {x y : ℝˢ} {U : X.Sub}

theorem slice_support (h : RadialModel B R s P E) (le : x ≤ y)
    (u : U ≤ (P.slice x y).range) : R U ≤ (E.slice x y).range := by
  have k : (Hom.id X - P.slice x y).image U ≤ ⊥ := by
    rw [Hom.image_le_iff]; intro z hz
    simp [(h.cold.slice_proj le).mem_range.mp (u hz)]
  have k' := (h.compl x y U).trans (h.mono k)
  rw [h.bot] at k'
  intro a z hz
  rw [(h.hot.slice_proj le).mem_range]
  symm; simpa [sub_eq_zero] using Hom.map_mem k' hz

theorem le_slice (h : RadialModel B R s P E) (le : x ≤ y) (U : X.Sub) :
    R (U ⊓ (P.slice x y).range) ≤ (E.slice x y).image (R U) := by
  apply le_trans _ ((h.hot.slice_proj le).inf_range _)
  exact le_inf (h.mono inf_le_left) (h.slice_support le inf_le_right)

theorem cut (h : RadialModel B R s P E) (x : ℝˢ) (U : X.Sub) :
    (E x).image (R U) ≤ R ((P x).image U) := by
  simpa [h.hot.slice_left,h.cold.slice_left] using h.slice s.a x U

theorem cut_support (h : RadialModel B R s P E)
    (u : U ≤ (P x).range) : R U ≤ (E x).range := by
  rcases le_total s.a x with le|le
  · rw [← h.hot.slice_left x]
    exact h.slice_support le (by rw [h.cold.slice_left]; exact u)
  · have e : (P x).range = ⊥ := by ext; simp [hx_mem,h.cold.of_le le,eq_comm]
    rw [e] at u
    rw [bot_unique u,h.bot]; exact bot_le

theorem slice_range (h : RadialModel B R s P E) (le : x ≤ y) :
    R (P.slice x y).range = (E.slice x y).range := by
  apply le_antisymm (h.slice_support le le_rfl)
  simpa [h.top] using h.slice x y ⊤

theorem cut_range (h : RadialModel B R s P E) (x : ℝˢ) : R (P x).range = (E x).range := by
  apply le_antisymm (h.cut_support le_rfl)
  simpa [h.top] using h.cut x ⊤

end RadialModel
end OAI.NumberTheory.RankCircuits.Square
