module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plan.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Belt.RibbonBelt
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.ShareTransfer
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Linarith

/-!
# Reading a peelable cube from its belts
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

variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF (bowl s.U v.lamp).C C}
    {p : Plan s v Z} {i : ℕ} {z : Z} {a : Bool}

section
variable {x : Qty} {u u' : ℚ} {A : Batch M.N} {b b' : Belt ((p.tag i z x A).post F)}
    {q : ℝ}

/-- Prediction from belt income. -/
lemma forecast (scale : F.Scales 1)
    (f : b.Filled (len _) ((p.cut i z a x u A).post F) q)
    {c : ℝ} (h : |b.r b.z - c * p.xi a x u z| ≤ q) :
    |(len _).sb (p.spot i z a x u A) - c * p.xi a x u z| ≤ 2*q := by
  rw [← scale.sb_eq,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add f.purse.balance h)

lemma cross_fee (scale : F.Scales 1)
    (f : b.Filled (len _) ((p.cut i z a x u A).post F) q)
    (f' : b'.Filled (len _) ((p.cut i z (!a) x u' A).post F) q)
    (k : (b.hit b.y).x.range ≤ b'.tap.x.range) :
    len _ ((p.spot i z a x u A).defect (p.spot i z (!a) x u' A)) ≤ 2*q := by
  rw [← straight_fee scale]
  exact Belt.carrier_y f f' k

end

variable {n : ℕ} {x : Vtx n → Qty} {u : Vtx n → ℚ} {B : Cuisine.Box M n}

lemma tease (scale : F.Scales 1)
    (b : ∀ h, Belt ((p.tag i z (x h) (B.obj h)).post F))
    (d : ∀ h t, Edge h t → Move ((b h).rail (b h).x) ((b t).rail (b t).x))
    (g : ∀ h t, Edge h t → Move ((b h).rail (b h).y) ((b t).rail (b t).y))
    {q r : ℝ}
    (f : ∀ h, (b h).Filled (len _) ((p.cut i z a (x h) (u h) (B.obj h)).post F) q)
    (slides : ∀ h t e, (b h).Slide (b t)
      ((p.move i z (x h) (x t) (B.edge h t e)).post F) (d h t e) (g h t e))
    (ks : NoGap (fun h => ((b h).rail (b h).x).x) (fun h t e => (d h t e).x))
    (bound : cuff n * q ≤ r) :
    p.Previewed i z a x u B r := by
  have nng := (f (fun _ => false)).purse.error_nonneg
  have two := (mul_le_mul_of_nonneg_right (cuff_two n) nng).trans bound
  refine ⟨fun h t e => ?_, fun h t e => ?_, fun k => ?_⟩
  · dsimp only
    rw [← trip_fee scale]
    exact ((slides h t e).spill (f h) (f t)).1.trans (by linarith)
  · dsimp only
    rw [← trip_fee scale]
    exact ((slides h t e).spill (f h) (f t)).2.trans two
  · rw [← layer_fee scale]
    refine le_trans ?_ bound
    exact peelBound _ (fun h t e => (d h t e).x) _ (fun h t e => (g h t e).x)
      (fun h => (b h).tap.x) (fun h => (b h).slide.x) _ k
      (fun h t e => (slides h t e).tap_x (f h).toTight (f t).toTight)
      (fun h t e => (slides h t e).slide_x (f h).toTight (f t).toTight)
      (fun h => (f h).purse) (ks k)
