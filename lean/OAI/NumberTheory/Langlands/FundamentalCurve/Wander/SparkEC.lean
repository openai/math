module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.Spark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.After
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Spark via EC -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wander

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} {Λ : Cardinal}

private lemma wall {A : R.Bundle}
    {p : Passage UFrame.omega (fun _ => R) R} {b : Bridge p (fun _ => A) A}
    {X : ℕ → A.Cut} {Y : A.Cut} (h : b.Cut X Y) :
    (b.tensor b).Cut (fun n => (X n).wall (X n)) (Y.wall Y) := by
  simpa only [Sb.wall, Sb.top_tensor, Sb.tensor_top] using
    (h.tensor b.Cut_top).sup (b.Cut_top.tensor h)

variable [LimitsAPI] [DiagonalAPI]

private lemma fixing (h : EC R Λ) (A : R.Bundle) {ι : Type} [Countable ι]
    (v : ι → A.Cut) :
    ∃ (p : Passage UFrame.omega (fun _ => R) R) (b : Bridge p (fun _ => A) A),
      ∀ i, b.Cut (fun _ => v i) (v i) := by
  obtain ⟨_,_,_,l,_,d,c,_,_,_,_,ct⟩ := h.exists_loop UFrame.omega
  have reg := l.pass.reg_src 0
  obtain ⟨r, e, k, g⟩ := ((c.isoC A.obj).and ((c.bundle_square A).and
    (eventually_countable_forall.mpr (fun i => c.backCut_sub A (v i))))).exists
  refine ⟨_, ((d.bridge A).after _ r.strong reg).via e.iso, fun i => ?_⟩
  have t := ((d.cut A (v i)).after _ r.strong reg).via (D := A) e.iso
  rw [show e.iso.hom = r.backC _ from rfl, k] at t
  exact (g i).rec (motive := fun y _ => Bridge.Cut _ (fun _ => v i) y) t

lemma spark (h : EC R Λ) : Spark R := by
  intro A n p δ hp f hf c ι _ z hz
  obtain ⟨_,b,e⟩ := fixing h A (fun i => Option.elim i p z)
  have xp : b.Cut _ p := e none
  have hy (j) : ↑(0:ℝ) ≤ A.d (f j) := by rw [EReal.coe_zero]; exact (hf j).ge
  obtain ⟨q, xq⟩ := b.exists_Cut_of_tight (tight_of_bdd f 0 (.of_forall hy))
  have y : A.Clear q := (n.nonpos _).antisymm
    (by simpa using xq.le_d (.of_forall hy))
  refine ⟨q, y, (cost_charge n hp y δ).mpr (((wall xp).inf (wall xq)).le_d
    (.of_forall fun j => (cost_charge n hp (hf j) δ).mp (c j))), fun i => ?_⟩
  have hi : rk (z i ⊔ q) = A.rank := tendsto_nhds_unique
    ((e (some i)).sup xq).tendsto_rk ((hz i).mono_left UFrame.omega_le_atTop)
  apply eq_of_le_of_rk_ge le_top
  rw [hi]
  exact (Sb.rk_top _).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Wander
