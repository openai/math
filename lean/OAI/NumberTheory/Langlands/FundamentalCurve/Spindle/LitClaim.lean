module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Lit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Batch.BatchClaim
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollEnergy

/-!
# Charged comparison through graded output
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C} {d : Drum S ι X Y}

namespace Scroll
variable (a : Scroll d)

lemma clear {U} (hu : d.reg U) : Batch.clear (l := a.wrap) (a.read U) :=
  fun i => hu.2 (a.k i)

lemma writes {u} (h : Batch.clear (l := a.wrap) u) : d.reg (a.write u) := by
  refine ⟨a.stable _, ?_⟩
  rw [← a.back u] at h
  intro j
  obtain ⟨i,rfl⟩ := a.k.surjective j
  exact h i

variable [Measured C]
variable {U V W Z : Sb Y}
open Damages
open scoped NNReal

lemma read_both (hu : d.g.split.Stable U) (hv : d.g.split.Stable V) :
    ∑ i, rk (a.read U i ⊓ a.read V i) = rk (U ⊓ V) := by
  simpa [a.read_inf] using a.rk_read (hu.inf hv)

lemma read_pair (hu : d.g.split.Stable U) (hv : d.g.split.Stable V) :
    ∑ i, rdist (a.read U i) (a.read V i) = rdist U V := by
  simp only [rdist,gap,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    a.rk_read hu,a.rk_read hv,a.read_both hu hv,a.read_both hv hu]

lemma read_bonus (hu : d.g.split.Stable U) (hv : d.g.split.Stable V)
    (hw : d.g.split.Stable W) (m : ℝ≥0) :
    ∑ i, (jaws (a.read U i) (a.read V i) m).bonus (a.read W i) = (jaws U V m).bonus W := by
  simp [jaws,Finset.sum_add_distrib,← Finset.mul_sum,a.read_both hw hu,a.read_both hw hv]

variable [LengthComplete C] (g : d.Good)
include g

lemma read_vertical (hu : d.reg U) (P) :
    ∑ i, (a.wrap.priceV i P).d (a.read U i) = (d.price P).d U := by
  rw [d.stack]
  simp only [Office.stack]
  conv_rhs => rw [← a.k.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (a.localV g i P).fee _ (hu.2 _)

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma read_call (hu : d.reg U) (hv : d.reg V) {P} (hp : M.PSD P) (m : ℝ≥0) (p) :
    ∑ i, (a.wrap.priceV i P).call (jaws (a.read U i) (a.read V i) m) p =
      (d.price P).call (jaws U V m) p := by
  rw [g.call hp _ (by simp [jaws,hu,hv])]
  conv_rhs => rw [← a.k.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (a.localV g i P).call
    ((jaws U V m).refMap (d.atCut (a.k i))) p

end Scroll

variable [Measured C] [LengthComplete C]
open Damages
open scoped NNReal

namespace Lit

variable {a : Scroll d} {H : S.Horizons} {x : M.Probe d.s.slot} {b : Grid d.s d.g}
variable (l : Lit a H x b)
include l
variable {U V W Z : Sb Y}


lemma sold (g : d.Good) (h : d.reg U) : b.d U = (d.price (M.square x)).d U := by
  have v i := l.lined.extendsV (l.batch.ad i) i (a.read U i) (a.clear h i)
  rw [l.paid h.1 (fun i => (v i).1),← a.read_vertical g h]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (v i).2.symm)

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma claim (g : d.Good) (h : a.wrap.Thick) (pin : H.Pinned Booth.laws) (cmp : Pin.ComparisonTheorem)
    (hu : d.reg U) (hv : d.reg V) (hw : d.g.split.Stable W) (hz : d.reg Z)
    {B T : ℝ} (hb : 0 < B) (ht : 0 < T) (m : ℝ≥0) (p : ℝ) :
    let v := d.price (M.square x)
    b.d W ≤ ↑(v.call (jaws U V m) p - ((jaws U V m).bonus W - p * rk W) +
      Batch.discount M.a B T m p * rdist W Z +
      budget M.a B T (a.wrap.tension (M.square x)).toReal (a.wrap.due x x)
        (len C X) (v.d U + v.d V) m p) := by
  dsimp only
  by_cases f : b.d W = ⊥
  · rw [f]; exact bot_le
  have k := l.accept hw f
  have s := l.batch.claim h pin cmp (a.clear hu) (a.clear hv) k (a.clear hz) hb ht m p
  simp only [Batch.loss,Office.obj,Batch.points,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum] at s
  rw [a.read_bonus hu.1 hv.1 hw,a.rk_read hw,a.read_call g hu hv (M.psd_square x),
    a.read_pair hw hz.1,a.read_vertical g hu,a.read_vertical g hv] at s
  rw [l.paid hw k,EReal.coe_le_coe_iff,Batch.tab]
  linear_combination s

end Lit

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
