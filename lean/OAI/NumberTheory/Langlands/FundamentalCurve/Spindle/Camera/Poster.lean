module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollColumn

/-!
# Grade masses and labels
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

def standard (g : Triple) : Mat3 := ![g 0+g 2,g 1+g 2,g 2]

variable (w)

abbrev Rows (i) := Fin (a.row i).n
abbrev sceneIdx (i) := w.choice (a.Rows i)

def mass (i) (k : a.sceneIdx w i) := rk ((a.spool w i).block k)

lemma mass_nonneg (i k) : 0 ≤ a.mass w i k := rk_nonneg _

lemma sum_mass (i) : ∑ k, a.mass w i k = 1 := by
  let t := a.spoolScroll w i
  simp only [mass,← t.k.sum_comp (fun k => rk ((a.spool w i).block k)),
    ← t.mass,t.F.sum_mass,Sb.rk_top,a.spool_size]

lemma mass_leaf (i k) : a.mass .leaf i k = (a.row i).prob k := by
  simp only [Sleeve.prob,a.unit,div_one]
  exact ((a.rowScroll i).mass k).symm

lemma mass_pair (v i k h) :
    a.mass (w.pair v) i (toLex (k,h)) = a.mass w i k * a.mass v i h := by
  simp only [mass,spool,Drum.word_pair]
  exact (congrArg _ ((a.spool w i).block_tensor (a.spool v i) k h)).trans (sizeTensor ..)

def avg (i) : (a.sceneIdx w i → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ k, a.mass w i k * f k
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' x _ := by simp [mul_left_comm _ x, Finset.mul_sum]

lemma avg_eq (i f) : a.avg w i f = ∑ k, a.mass w i k * f k := rfl

lemma avg_leaf (i f) : a.avg .leaf i f = (a.row i).expect f := by
  simp [avg_eq,mass_leaf,Sleeve.expect]
  exact Fintype.sum_congr _ _ (fun _ => rfl)

lemma avg_const (i t) : a.avg w i (fun _ => t) = t := by simp [avg_eq,← Finset.sum_mul,a.sum_mass]
lemma avg_mul (i t f) : a.avg w i (fun k => t * f k) = t * a.avg w i f := map_smul _ t _
lemma avg_mul' (i f t) : a.avg w i (fun k => f k * t) = a.avg w i f * t := by
  simp only [mul_comm _ t,a.avg_mul]

lemma avg_sum {ι : Type} [Fintype ι] (i) (f : ι → _ → ℝ) :
    a.avg w i (fun k => ∑ j, f j k) = ∑ j, a.avg w i (f j) := by
  rw [← map_sum]; congr 1; ext; simp

lemma avg_pair (v i f) :
    a.avg (w.pair v) i f = a.avg w i fun k => a.avg v i fun h => f (toLex (k,h)) := by
  simp only [avg_eq]
  let e : a.sceneIdx w i × a.sceneIdx v i ≃ a.sceneIdx (w.pair v) i := toLex
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,← mul_assoc]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * _) (a.mass_pair w v i k j)

lemma avg_one (i) (j : w.pos) (f : a.Rows i → ℝ) :
    a.avg w i (fun k => f (w.axis k j)) = a.avg .leaf i f := by
  induction w with
  | leaf => rfl
  | pair u v ih jh =>
    rw [avg_pair]
    cases j with
    | inl j =>
      change a.avg u i (fun k => a.avg v i (fun _ => f (u.axis k j))) = _
      simp [avg_const,ih]
    | inr j =>
      change a.avg u i (fun _ => a.avg v i (fun h => f (v.axis h j))) = _
      rw [avg_const,jh]

lemma avg_sep (i) (j l : w.pos) (h : j ≠ l) (f g : a.Rows i → ℝ) :
    a.avg w i (fun k => f (w.axis k j) * g (w.axis k l)) =
      a.avg .leaf i f * a.avg .leaf i g := by
  induction w with
  | leaf => exact (h (by cases j; cases l; rfl)).elim
  | pair u v ih jh =>
    rw [avg_pair]
    cases j <;> cases l <;> simp [Tree.axis,avg_const]
    · exact ih _ _ (fun e => h (by rw [e]))
    · simp_rw [avg_mul]
      rw [avg_mul',avg_one,avg_one]
    · simp_rw [avg_mul' (w := v)]
      rw [avg_mul,avg_one,avg_one]
    · exact jh _ _ (fun e => h (by rw [e]))

def label (i) (k : a.sceneIdx w i) : LeafBox Λ w :=
  (a.r.key i w k, fun j => standard (a.g i (w.axis k j)))

abbrev chain (c i) := (a.roll w c i).F
abbrev idx (c i) := (a.dial w c i).k
abbrev placard (c i j) := a.label w i (a.idx w c i j)

lemma size_mass (c i j) :
    (a.chain w c i).mass j = Fintype.card c.pos * a.mass w i (a.idx w c i j) :=
  ((a.dial w c i).mass j).trans (Scroll.col_block ..)

lemma across (c i) (f : LeafBox Λ w → ℝ) :
    ∑ j, (a.chain w c i).mass j * f (a.placard w c i j) =
      Fintype.card c.pos * a.avg w i (f ∘ a.label w i) := by
  rw [avg_eq,← (a.idx w c i).sum_comp,Finset.mul_sum]
  simp only [size_mass,mul_assoc,Function.comp_apply,placard]

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
