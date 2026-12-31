module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Tease
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch.PitchSlide
import Mathlib.Tactic.Ring

/-!
# Preview estimates at one row and mask
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Pitch
variable {p : Plan s v Z} {i : ℕ} {z : Z} {D : Pitch p i z} {ok : D.Stamp}

variable [LengthComplete (bowl s.U v.lamp).C]
    (l : D.Works ok) {a : Bool} {w : Qty} {u : ℚ} {ε : ℝ}
include l

section
variable {A : I → Tokens} {m : I → Marker} {E : Battery M} {c : ℝ}

lemma predicts (g : D.Admits ok a w u (ε/2)) (h : Slot s A m w E c) :
    |(len _).sb (p.spot i z a w u (.word A E)) - c * p.xi a w u z| ≤ ε*c := by
  obtain ⟨cn,r⟩ := g.worn h
  obtain ⟨t,k⟩ := r.token
  rw [show ε*c = 2*((ε/2)*c) by ring]
  apply forecast l.scale (r.filled l cn k g.quiet)
  change |D.earn a w u * c - _| ≤ _
  rw [mul_comm c,← sub_mul,abs_mul,abs_of_nonneg cn]
  exact mul_le_mul_of_nonneg_right g.agrees cn

lemma carrier (g : D.Admits ok a w u (ε/2)) {u'} (g' : D.Admits ok (!a) w u' (ε/2))
    (r : D.Crosses a w u u') (h : Slot s A m w E c) :
    len _ ((p.spot i z a w u (.word A E)).defect (p.spot i z (!a) w u' (.word A E))) ≤ ε*c := by
  obtain ⟨cn,f⟩ := g.worn h
  obtain ⟨_,f'⟩ := g'.worn h
  obtain ⟨t,k⟩ := f.token
  rw [show ε*c = 2*((ε/2)*c) by ring]
  apply cross_fee l.scale (f.filled l cn k g.quiet) (f'.filled l cn k g'.quiet)
  change (_ ≫ₐ t.x.hom).range ≤ (_ ≫ₐ t.x.hom).range
  erw [Mor.range_seq,Mor.range_seq]
  exact t.x.hom.push_mono (r h)

end

variable {n : ℕ} {Y : Fin n → I → Tokens} {G : Battery M}
    {f : ∀ j, StepOp (Y j) G}
    {x : Vtx n → Qty} {U : Vtx n → ℚ}
    {A : Vtx n → I → Tokens} {m : I → Marker} {E : Battery M} {c : ℝ}
    {b : Bool}

lemma fee (g : ∀ t, D.Admits ok a (x t) (U t) (ε / cuff n))
    (hw : (Seat.arm D.x D.y b).F.supports w)
    (hu : a ≠ b → u = 0)
    (step : ∀ h t, Edge h t → x t = x h + w ∧ U t = U h + u)
    (pay : D.Pass b w u f)
    (packed : Packed s f A m x E c)
    (packed' : Packed D.arena.wharf.st f A m x E c) :
    p.Previewed i z a x U (strideBox f A E) (ε*c) := by
  let B := strideBox f A E
  have h t := (g t).worn (packed.slot t)
  choose T Tk using fun t => (h t).2.token
  have fill (t) : (D.belt a (x t) (U t) (B.obj t) c (T t)).Filled (len _)
      (D.flag a (x t) (U t) (B.obj t)) (ε / cuff n * c) :=
    (h t).2.filled l (h t).1 (Tk t) (g t).quiet
  have bill (r : ℚ) (k : ∀ t, Room (D.d a) (U t) (U t+r)) :
      Receipt D.B D.duo D.P D.h
        (fun t => D.node a (x t) (U t+r) (B.obj t)) B.edge := by
    refine pay l.wide (fun t => D.path a (x t) (U t+r)) (fun t => (g t).fits (k t)) ?_
      (c := c) (m := m) ?_
    · intro i j e
      rw [(step i j e).1,(step i j e).2,add_right_comm _ u]
      exact D.L.hop l.disjoint hw hu ..
    · have eq : (fun t => (D.path a (x t) (U t+r)).cost) = x :=
        funext fun t => (g t).balanced.cost ..
      rwa [eq]
  have lo := bill (D.d a) (fun t => (fill t).room_x)
  have hi := bill (2*D.d a) (fun t => (fill t).room_y)
  refine tease l.scale (fun t => D.belt a _ _ _ c (T t))
    (fun _ _ e => D.fork _ _ _ _ _ (B.edge _ _ e))
    (fun _ _ e => D.fork _ _ _ _ _ (B.edge _ _ e)) fill
    (fun i j e => slides l (h i).2.cropped (h j).2.cropped (Tk i) (Tk j) _
      (lo.earns i j e) (hi.earns i j e)) (fun k => (lo.ks k).le) ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (cuff_pos n).ne']
