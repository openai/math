module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Name
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Drum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel.ReelPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageCover
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel.ReelCost
import OAI.CategoryTheory.Langlands.TensorRightExactness
import OAI.NumberTheory.Langlands.AFBasic

/-! # The home signature -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)
  {X Y : C} (x : Point R)

open Filter Topology

variable {q}

private theorem ash_joint {a b : q.D} (f : Mor a b)
    {M} {p : Mor (q.U b) M} (hx : ExactA (q.U.map f) p) (he : p.Epic)
    (n : q.Name X) :
    ∃ g : Mor _ (M ⊗ₒ q.ash n), ExactA (q.U.map (Reel.joint f n)) g ∧ g.Epic := by
  have j := exact_desc_tensor (fun _ => R.rightExact_left _)
    (fun _ => R.rightExact_right _) hx he (q.U.map n.f).exact_range (Sb.proj_epic _)
  refine ⟨_,?_,j.2⟩
  apply ExactA.iff_range.mpr
  erw [Reel.joint,splitRange, ← j.1.range, bip.range_desc]
  rfl

variable [Abel C] [Measured C] [TensorMeasured C] {ρ : ℝ}

def reads (B : Home q.ops) : ∀ X, q.Name X → ℝ :=
  fun _ n => rk (B.cut n) / len C B.H

def reach (q : Quill R C) :=
  closure (reads '' {B : Home q.ops | 0 < len C B.H})

def beat (q : Quill R C) (u : R.C → ℝ) : ∀ X, q.Name X → ℝ :=
  fun X n => len C X - u (q.ash n)

private theorem one_beat (w : Well q ρ) (pos : 0 < ρ) (pr : q.Printed)
    (M : R.C) [IsTorsion M] (hm : 0 < R.deg M) :
    q.beat (Point.ratio R.deg M) ∈ q.reach := by
  obtain ⟨a,b,f,p,hx,he⟩ := pr M
  let B (n : ℕ) : Home q.ops := (w.rolling n).reel.bench f
  have t : Tendsto (fun n => len C (B n).H) atTop (𝓝 (ρ * R.deg M)) :=
    w.bill f hx he
  refine isClosed_closure.mem_of_tendsto (f := fun n => reads (B n)) (b := atTop) ?_ ?_
  · refine tendsto_pi_nhds.mpr fun X => tendsto_pi_nhds.mpr fun z => ?_
    obtain ⟨g,hg,eg⟩ := ash_joint f hx he z
    have e := ((t.mul_const (len C X)).sub (w.bill _ hg eg)).div t (mul_pos pos hm).ne'
    rw [sub_div,mul_div_cancel_left₀ _ (mul_pos pos hm).ne',
      mul_div_mul_left _ _ pos.ne'] at e
    refine e.congr (fun n => ?_)
    exact congrArg (· / _) ((w.rolling n).reel.cost f z).symm
  · filter_upwards [t.eventually (lt_mem_nhds (mul_pos pos hm))] with n hn
    exact subset_closure ⟨_,hn,rfl⟩

theorem Well.approaches (w : Well q ρ) (pos : 0 < ρ) (pr : q.Printed)
    (hi : Compared (q.film x)) (hx : x.coord ∈ Point.ratioSet R.deg) :
    Approaches q.ops (q.truth x).size := by
  have cb : Continuous q.beat := continuous_pi fun _ => continuous_pi fun _ =>
    continuous_const.sub (continuous_apply _)
  have sub : Point.ratios R.deg ⊆ q.beat ⁻¹' q.reach := by
    rintro _ ⟨M,⟨t,p⟩,rfl⟩
    exact one_beat w pos pr M p
  have mem : q.beat x.coord ∈ q.reach :=
    closure_minimal sub (isClosed_closure.preimage cb) hx
  let l : Filter (Home q.ops) :=
    comap reads (𝓝 (q.beat x.coord)) ⊓ 𝓟 {B | 0 < len C B.H}
  have t : Tendsto reads l (𝓝 (q.beat x.coord)) := tendsto_iff_comap.mpr inf_le_left
  refine ⟨_,l,id, ?_,mem_of_superset (mem_inf_of_right (mem_principal_self _))
    (fun _ => id),fun {X} n => ?_⟩
  · unfold l
    rw [neBot_inf_comap_iff_map',map_principal]
    exact mem_closure_iff_clusterPt.mp mem
  · change Tendsto _ l (𝓝 ((q.truth x).size n))
    rw [q.true_size x n,hi.size]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t X) n

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
