module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Carousel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stamp

/-!
# Individual letter moments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

abbrev Payoff (w) := ∀ i, a.sceneIdx w i → ℝ

def Value (w) (f : a.Payoff w) (t : ℝ) := Tendsto (fun i => a.avg w i (f i)) U.f (𝓝 t)

variable {a}

namespace Value
variable {f g : a.Payoff w} {t s : ℝ}

lemma add (h : a.Value w f t) (k : a.Value w g s) :
    a.Value w (fun i j => f i j + g i j) (t+s) :=
  (Tendsto.add h k).congr fun _ => (map_add _ _ _).symm

lemma sub (h : a.Value w f t) (k : a.Value w g s) :
    a.Value w (fun i j => f i j - g i j) (t-s) :=
  (Tendsto.sub h k).congr fun _ => (map_sub _ _ _).symm

lemma mul (c) (h : a.Value w f t) : a.Value w (fun i j => c * f i j) (c*t) :=
  (Tendsto.const_mul c h).congr fun _ => (a.avg_mul ..).symm

lemma congr (h : a.Value w f t) (e : ∀ i j, f i j = g i j) (r : t = s) : a.Value w g s :=
  r ▸ (show f = g from funext fun i => funext (e i)) ▸ h

lemma sum {ι : Type} [Fintype ι] {f : ι → a.Payoff w} {t : ι → ℝ}
    (h : ∀ j, a.Value w (f j) (t j)) :
    a.Value w (fun i k => ∑ j, f j i k) (∑ j, t j) :=
  (tendsto_finsetSum _ (fun j _ => h j)).congr fun _ => (a.avg_sum ..).symm

variable {f₁ f₂ : a.Payoff .leaf}

lemma enter (j : w.pos) (h : a.Value .leaf f₁ t) :
    a.Value w (fun i k => f₁ i (w.axis k j)) t :=
  (Tendsto.congr (fun i => (a.avg_one w i j (f₁ i)).symm) h)

lemma sep {j l : w.pos} (n : j ≠ l) (h : a.Value .leaf f₁ t) (k : a.Value .leaf f₂ s) :
    a.Value w (fun i k => f₁ i (w.axis k j) * f₂ i (w.axis k l)) (t*s) :=
  (Tendsto.mul h k).congr fun _ => (a.avg_sep _ _ _ _ n ..).symm

variable {e : ∀ i, a.sceneIdx w i → Mat3}

lemma evalQuad (x) (h : ∀ j, a.Value w (fun i k => e i k j) 0) :
    a.Value w (fun i k => LeafBox.quad (e i k) x) 0 :=
  ((((h 0).mul (x 0^2)).add ((h 1).mul (x 1^2))).add
    ((h 2).mul (2*x 0*x 1))).congr (by intros; unfold LeafBox.quad; ring) (by simp)

lemma std (h : ∀ j, a.Value w (fun i k => e i k j) 0) (j : Fin 3) :
    a.Value w (fun i k => standard (e i k) j) 0 := by
  fin_cases j
  · exact ((h 0).add (h 2)).congr (fun _ _ => rfl) (zero_add _)
  · exact ((h 1).add (h 2)).congr (fun _ _ => rfl) (zero_add _)
  · exact h 2

open LeafBox Stamp

lemma polar (m : Mat3) (h : ∀ x, a.Value w (fun i k => quad (e i k) x * f i k) (quad m x))
    (j : Fin 3) :
    a.Value w (fun i k => e i k j * f i k) (m j) := by
  fin_cases j
  · simpa [quad,Stamp.left] using h Stamp.left
  · simpa [quad,Stamp.right] using h Stamp.right
  · apply ((((h (Stamp.left+Stamp.right)).sub (h Stamp.left)).sub (h Stamp.right)).mul (1/2)).congr
    · intros; simp [quad,Stamp.left,Stamp.right]; ring
    · simp [quad,Stamp.left,Stamp.right]; ring

end Value

open LeafBox
variable (a)

abbrev inkG (i) (k : a.Rows i) := standard (a.g i k)
abbrev inkT (i) (k : a.Rows i) := ofToll (a.τ (a.r.tag i k))

lemma inkT_eq (i k) : a.inkT i k = standard (a.r.dot a.τ i k) := by
  funext j; fin_cases j <;> simp [standard,Negative.dot,dots,inkT,ofToll]

lemma inkG_val (j) : a.Value .leaf (fun i k => a.inkG i k j) 0 := by
  refine Value.std (a := a) (w := .leaf) (e := a.g) (fun t => tendsto_const_nhds.congr fun i => ?_) j
  rw [a.avg_leaf]
  exact ((a.fair.labels i).sum (a.fair.valid i) Booth.laws t).symm

lemma leaf_value {f : ∀ i, a.Rows i → ℝ} {t : ℝ}
    (h : Tendsto (fun i => (a.row i).expect (f i)) U.f (𝓝 t)) :
    a.Value .leaf f t :=
  h.congr fun _ => (a.avg_leaf ..).symm

lemma inkT_val (j) : a.Value .leaf (fun i k => a.inkT i k j) 0 := by
  simp only [inkT_eq]
  exact Value.std (a := a) (w := .leaf) (e := a.r.dot a.τ)
    (fun j => a.leaf_value (a.fair.mean j)) j

lemma inkT_det : a.Value .leaf (fun i k => det3 (a.inkT i k)) 0 :=
  (a.leaf_value a.fair.dt).congr (fun i k => by
    rw [inkT_eq]; simp [det3,standard,det]; ring) rfl

lemma ink_diag (x y) :
    a.Value .leaf (fun i k => quad (a.inkG i k) x * quad (a.inkT i k) y)
      (M.a * dotProduct x y ^ 2) := by
  simp only [inkG,inkT_eq,quad_std]
  exact a.leaf_value (a.fair.cross x y)

def gram (c : ℝ) (j l : Fin 3) := if j ≠ l then 0 else if j = 2 then c/2 else c

lemma ink_cross (j l) :
    a.Value .leaf (fun i k => a.inkG i k j * a.inkT i k l) (gram M.a j l) := by
  let Y (y : Plane) : Mat3 := ![M.a * y 0^2, M.a * y 1^2, M.a * y 0 * y 1]
  have g y : a.Value .leaf (fun i k => a.inkG i k j * quad (a.inkT i k) y) (Y y j) := by
    refine Value.polar (a := a) (w := .leaf) (e := a.inkG)
      (f := fun i k => quad (a.inkT i k) y) (Y y)
      (fun x => (a.ink_diag x y).congr (fun _ _ => rfl) ?_) j
    simp [quad,Y,dotProduct,Fin.sum_univ_two]; ring
  simp only [mul_comm (a.inkG _ _ _)]
  refine Value.polar (a := a) (w := .leaf) (e := a.inkT)
    (f := fun i k => a.inkG i k j) (gram M.a j)
    (fun y => (g y).congr (fun _ _ => mul_comm ..) ?_) l
  fin_cases j <;> simp [Y,quad,gram]
  ring

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
