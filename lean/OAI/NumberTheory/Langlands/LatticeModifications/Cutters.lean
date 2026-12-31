module

public import OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Frames.Shear

/-!
# Global chart for mosaic center

On the matrix input space we have a short list of functions (cutters)
whose simultaneous vanishing is the polygon return condition on the
whole mosaic, and a single principal open around the center. On that open
there is a global shear action by translations of the cutters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  {w : List (Step n E)}

namespace Polygon

namespace Input

@[simp] lemma trail_zero (x : Input w R) : x.trail 0 = 1 := Fin.partialProd_zero _

lemma map_trail (f : R →+* S) (x : Input w R) (v : Fin (w.length+1)) :
    Gauge.map f (x.trail v) = (x.map f).trail v := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih => rw [trail_succ, trail_succ, map_mul, ih]; rfl

lemma exists_trail (k : Input w R) :
    ∃ x : Input w R, ∀ i : Fin w.length, x.trail i.succ = k i := by
  let t : Fin (w.length+1) → Gauge n E R := Fin.cons 1 k
  let x : Input w R := fun i => (t i.castSucc)⁻¹ * t i.succ
  have h (v) : x.trail v = t v := by
    induction v using Fin.induction with
    | zero => rw [trail_zero]; rfl
    | succ i ih => rw [trail_succ, ih]; exact mul_inv_cancel_left ..
  exact ⟨x, fun i => h i.succ⟩

lemma trail_ext {x y : Input w R}
    (h : ∀ i : Fin w.length, x.trail i.succ = y.trail i.succ) : x = y := by
  have eq (v) : x.trail v = y.trail v := by
    cases v using Fin.cases with
    | zero => simp
    | succ i => exact h i
  funext i
  have := h i
  rw [trail_succ, trail_succ, eq] at this
  exact mul_left_cancel this

end Input

lemma map_frames (f : R →+* S) (b : Polygon w) (x : Input w R) :
    (b.frames x).map f = b.frames (x.map f) := by
  funext i
  exact congrFun (x.map_trail f (b.edge i).succ) _

end Polygon

namespace Mosaic

open Polygon

variable (a : Mosaic w)

abbrev Cells := Σ b : a.Block, b.val.Cells

lemma card_cells : Fintype.card a.Cells = a.dim := by
  rw [dim, Fintype.card_sigma]
  simp only [Polygon.card_cells]

/-- Global cutters. -/
def cutters (x : Input w R) : a.Cells → R :=
  fun c => (c.1.val.frames x).cut c.2

lemma cutters_zero_iff (x : Input w R) :
    a.cutters x = 0 ↔ ∀ b : a.Block, (b.val.frames x).cut = 0 := by
  exact ⟨fun h b => funext fun c => congrFun h ⟨b, c⟩, fun h => funext fun c =>
    congrFun (h c.1) c.2⟩

lemma cutters_iff_test (x : Input w R) :
    a.cutters x = 0 ↔ ∀ b : a.Block, b.val.test 0 x = 0 := by
  rw [cutters_zero_iff]
  exact forall_congr' fun b => b.val.cut_iff_test x (a.total _ b.property)

def denom (x : Input w R) : R :=
  ∏ b : a.Block, (b.val.frames x).det (a.total _ b.property)

lemma isUnit_denom (x : Input w R) :
    IsUnit (a.denom x) ↔ ∀ b : a.Block, IsUnit ((b.val.frames x).det (a.total _ b.property)) := by
  simp [denom, IsUnit.prod_iff]

lemma denom_of_zero {x : Input w R} (h : a.cutters x = 0) :
    IsUnit (a.denom x) :=
  (a.isUnit_denom x).mpr fun b => Frames.isUnit_det_of_cut _ _ ((a.cutters_zero_iff x).mp h b)

lemma map_cutters (f : R →+* S) (x : Input w R) (c : a.Cells) :
    f (a.cutters x c) = a.cutters (x.map f) c := by
  rw [cutters, Frames.map_cut, map_frames]; rfl

lemma map_denom (f : R →+* S) (x : Input w R) :
    f (a.denom x) = a.denom (x.map f) := by
  simp only [denom, map_prod, Frames.map_det, map_frames]

def slot : (Σ b : a.Block, b.val.Edge) → Fin w.length × E :=
  fun s => (s.1.val.edge s.2, s.1.val.factor)

lemma slot_injective : Function.Injective a.slot := by
  rintro ⟨b, i⟩ ⟨c, j⟩ h
  rcases Prod.mk.inj h with ⟨h, l⟩
  change b.val.edge i = c.val.edge j at h
  have eq : b = c := Subtype.ext <| a.unique b.property c.property l (b.val.holds_edge i)
    (by rw [h]; exact c.val.holds_edge j)
  subst c
  rw [b.val.edge_injective h]

/-- Shear relation. -/
structure Shear (x y : Input w R) (z : a.Cells → R) : Prop where
  localFrame : ∀ b : a.Block, Frames.Shear (b.val.frames x) (b.val.frames y) (fun c => z ⟨b, c⟩)
  other : ∀ i e, (i,e) ∉ Set.range a.slot → x.trail i.succ e = y.trail i.succ e

lemma shear_refl (x : Input w R) : a.Shear x x 0 :=
  ⟨fun _ => Frames.shear_refl _, fun _ _ _ => rfl⟩

namespace Shear

variable {a} {x y : Input w R} {z : a.Cells → R} (h : a.Shear x y z)
include h

lemma trans {t : Input w R} {v : a.Cells → R} (g : a.Shear y t v) :
    a.Shear x t (z+v) :=
  ⟨fun b => (h.localFrame b).trans (g.localFrame b),
    fun i e l => (h.other i e l).trans (g.other i e l)⟩

lemma unique (hx : IsUnit (a.denom x)) {t : Input w R} (g : a.Shear x t z) :
    y = t := by
  apply Input.trail_ext
  intro i
  funext e
  by_cases hs : (i,e) ∈ Set.range a.slot
  · obtain ⟨⟨b,j⟩, hs⟩ := hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact congrFun ((h.localFrame b).unique ((a.isUnit_denom x).mp hx b) (g.localFrame b)) j
  · exact (h.other i e hs).symm.trans (g.other i e hs)

lemma cutters : a.cutters y = a.cutters x + z :=
  funext fun c => congrFun (h.localFrame c.1).cut c.2

lemma denom : a.denom y = a.denom x :=
  Finset.prod_congr rfl fun b _ => (h.localFrame b).det _

lemma map (f : R →+* S) : a.Shear (x.map f) (y.map f) (f ∘ z) where
  localFrame b := by
    rw [← map_frames, ← map_frames]
    exact (h.localFrame b).map f
  other i e he := by
    rw [← Input.map_trail, ← Input.map_trail, Gauge.map_apply, Gauge.map_apply, h.other i e he]

end Shear

lemma exists_shear {x : Input w R} (hx : IsUnit (a.denom x)) (z : a.Cells → R) :
    ∃ y, a.Shear x y z := by
  choose l hl using fun b => Frames.exists_shear ((a.isUnit_denom x).mp hx b)
    (fun c => z ⟨b,c⟩)
  let k := Function.extend a.slot (fun p => l p.1 p.2)
    (fun p => x.trail p.1.succ p.2)
  obtain ⟨y, hy⟩ := Input.exists_trail (fun i e => k (i,e))
  refine ⟨y, ?_, ?_⟩
  · intro b
    have : b.val.frames y = l b := by
      funext j
      rw [frames, hy]
      exact a.slot_injective.extend_apply _ _ ⟨b,j⟩
    rw [this]
    exact hl b
  · intro i e he
    rw [hy]
    symm
    exact Function.extend_apply' _ _ _ he

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
