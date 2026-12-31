module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stocking
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Clamping a belt along the wide wire
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]

variable {U : UFrame I} {p q : Lamps M} {w : Wash U p q}
    {a : Batch M.N} {g : (plank U q).ok (glow q a)}

namespace Wash

lemma low_free {v : Vault p} {r : Ready U v a} {f} (m : w.Mirror g v r f) :
    (w.copy g).push (v.cut U a true) = ⊥ := by
  have h := Sq.Square.carries m |>.lo
  rw [r.sq_lo,Sq.refl_lo] at h
  exact bot_unique h

/-- Clamping inputs in a wide wire, with a one-bump cost estimate. -/
structure Wraps (w : Wash U p q) (g : (plank U q).ok (glow q a))
    (v : ℚ → Vault p) (z d : ℚ)
    (S : ℚ → Sb (wire U p a)) (T : ℚ → Sb (meal U q a)) (ε : ℝ) : Prop where
  prints (x) : Room d z x → w.Prints g (S x) (T x)
  keeps (x) : Room d z x → S x ≤ (v x).cut U a false ⊔ (v 0).cut U a true
  enters : (v (z+d)).cut U a false ≤ S z
  cost : (len _).sb (T z) ≤ (len _).sb (T (z+d)) + ε

def loosen (U : UFrame I) (v : ℚ → Vault p) (a : Batch M.N) (x y : ℚ) :=
  (v x).map (v y) U (Tape.id M a)

lemma Wraps.clamp {v z d S T ε}
    (h : w.Wraps g v z d S T ε)
    (nn : 0 ≤ z) (dp : 0 < d)
    (ready : ∀ x, Room d z x → Ready U (v x) a)
    (pays : ∀ x y, Room d z x → 0 ≤ y → y ≤ x → (v x).Earns (v y) U (Tape.id M a))
    {i : IsoA ((v 0).cash U a) (w.F (meal U q a))} {r}
    (m : w.Mirror g (v 0) r i.hom) :
    Clasp (loosen U v a) i d z (w.F.sub (T z)) ∧
    (len _).sb (w.F.sub (T z)) ≤ (len _).sb (loosen U v a (z+d) 0 ≫ₐ i.hom).range + ε := by
  have mid : Room d z z := ⟨nn,by linarith⟩
  have plus : Room d z (z+d) := ⟨by linarith, by linarith⟩
  let V x := (v x).cut U a false
  let R x := (loosen U v a x 0 ≫ₐ i.hom).range
  have img x (rx : Room d z x) : (light U (films p)).sub (R x) = (w.copy g).push (V x) :=
    (m.compose (r' := ready x rx) (pays x 0 rx le_rfl rx.1)).image
  have sat := light_sat U (films p)
  have push x y (rx : Room d z x) (ry : Room d z y) (yx : y ≤ x) :
      w.F.sub (T x) ≤ R y := by
    have le : V x ≤ V y := by simpa [id_wire] using pays x y rx ry.1 yx false
    apply sat.faithful.sub_le_sub.mp
    rw [img y ry, ← h.prints x rx]
    apply ((w.copy g).push_mono (h.keeps x rx)).trans
    rw [Mor.push_sup,low_free m,sup_bot_eq]
    exact Mor.push_mono _ le
  refine ⟨⟨?_,fun p => push _ _ mid ⟨by linarith,by linarith⟩ (by linarith)⟩,?_⟩
  · apply sat.faithful.sub_le_sub.mp
    rw [img _ plus, ← h.prints _ mid]
    exact Mor.push_mono _ h.enters
  · have scale : w.F.Scales 1 := w.down.scales _ _
    rw [scale.sb_eq]
    apply h.cost.trans
    erw [← scale.sb_eq (T (z+d))]
    exact add_le_add ((len _).sb_mono (push _ _ plus plus le_rfl)) le_rfl
