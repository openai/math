module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.BoreBase
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Drill

/-!
# Compatibility with old strokes; all enlarged strokes natural
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

variable (F : Frame P) {x y : F.seed.Obj}

/-- Agreement on old strokes, literally every year (live or not). -/
theorem of_stroke (b : Boosts P) (f : F.seed.edge x y) (p) (i : I) :
    (b i).push.map (F.stroke f p i) = (F.enter b f).stroke p.val.box i := by
  let u := (F.shoot f).mx.val i (P.v.mask i)
  change (b i).map
    (P.M.fire i ((u.wl (P.bill.stamp.batch i)).wr (p.val.box i))) = _
  rw [drill_tube, drill_wr, drill_wl]
  rfl

open _root_.CategoryTheory in
/-- Tester arrows intertwine all enlarged strokes eventually, even before a
liveness restriction. -/
theorem stroke_natural (a : P.Valid) (h : F.Sound) {b : Boosts P}
    (f : Edge b (F.grain x) (F.grain y)) {p q : F.book.Packet} (g : p ⟶ q) :
    ∀ᶠ i in P.U.f,
      f.stroke p.val.box i ≫ₐ (b i).push.map (F.amap y g i) =
        (b i).push.map (F.amap x g i) ≫ₐ f.stroke q.val.box i := by
  obtain ⟨_, _, _, a⟩ := a
  filter_upwards [f.supports, h.uses g, a.scenery.region_disjoint] with i e u d
  exact bore_square (b i) ((f.mat i).wl (P.bill.stamp.batch i))
    ((F.book.rep g).val i (P.v.mask i))
    (commute_wl _ (fun _ _ _ _ => (b i).commute e (u _ _ _) d) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
