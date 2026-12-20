module

public import OAI.NumberTheory.RankCircuits.Assembly.Param

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

open scoped Matrix

abbrev Vec := (Fin 2 → ℝ) × ℝ
local notation "Mat" => GL (Fin 2) ℝ

def flat (g : Mat) (u : Vec) := ofRow (SPD.flat g u.1) u.2

theorem dsq_flat (r : ℝ) (g : Mat) (u v : Vec) :
    dsq r (flat g u) (flat g v) =
      ∑ i, (v.1 i-u.1 i)^2 + r/2*(v.2-u.2)^2 := by
  rw [dsq,flat,flat,row_ofRow,row_ofRow,SPD.dsq_flat]
  rfl

theorem chord_flat (g : Mat) (u v : Vec) (t) :
    (flat g u).chord (flat g v) t = flat g ((1-t) • u + t • v) := by
  rw [chord,flat,flat,row_ofRow,row_ofRow,SPD.chord_flat]
  rfl

def Generic (g : Mat) : Prop := ∀ i, g.val i 1 ≠ 0

theorem sum_two {i j : Fin 2} (h : i ≠ j) (f : Fin 2 → ℝ) :
    ∑ k, f k = f i + f j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact add_comm ..
  · contradiction

private theorem kill {g : Mat} {i j : Fin 2} (h : i ≠ j) (hj : g.val j 1 = 0) :
    ∃ a b θ, ∀ v : Fin 2 → ℝ,
      SPD.flat g v = SPD.hv (a + v j) (b + v i) θ := by
  let o := SPD.flat g 0
  refine ⟨o.logH, o.logV, o.theta, fun v => ?_⟩
  have entry (v : Fin 2 → ℝ) k :
      (SPD.flat g v).mat k 1 = g.val i k * exp (v i) * g.val i 1 := by
    rw [SPD.flat,SPD.mat_pull,SPD.mat_diagE,Matrix.mul_apply,sum_two h]
    simp [hj]
  have hv : (SPD.flat g v).logV = o.logV + v i := by
    apply exp_injective
    rw [exp_add,SPD.exp_logV,SPD.exp_logV,entry,entry]
    simp; cash
  have hh : (SPD.flat g v).logH = o.logH + v j := by
    rw [SPD.logH,SPD.logH,hv,SPD.logdet_flat,SPD.logdet_flat,sum_two h]
    simp; cash
  have ht : (SPD.flat g v).theta = o.theta := by
    rw [SPD.theta,SPD.theta,div_eq_div_iff (SPD.posDef _).diag_pos.ne'
      (SPD.posDef _).diag_pos.ne',entry,entry,entry,entry]
    cash
  rw [← hh,← hv,← ht,SPD.hv_coords]

theorem exists_flat_generic {p q : Param} (h : p.θ ≠ q.θ) :
    ∃ g, Generic g ∧ ∃ u v, p = flat g u ∧ q = flat g v := by
  obtain ⟨g,u,v,hu,hv⟩ := SPD.exists_flat p.row q.row
  have hp : p = ofRow (SPD.flat g u) p.c := by rw [← hu,ofRow_row]
  have hq : q = ofRow (SPD.flat g v) q.c := by rw [← hv,ofRow_row]
  refine ⟨g,?_,(u,p.c),(v,q.c),hp,hq⟩
  intro j hj
  obtain ⟨i,hi⟩ := exists_ne j
  obtain ⟨a,b,θ,hv⟩ := kill hi hj
  apply h
  rw [hp,hq,hv,hv]
  simp [ofRow]

theorem chart {g : Mat} (hg : Generic g) {i j : Fin 2} (h : i ≠ j) :
    ∃ k a b θ, ∀ v, ((flat g v).shear k).row.pull SPD.swapXY =
      SPD.hv (a+v.1 j) (b+v.1 i) θ := by
  let k := -(g.val j 0) / g.val j 1
  let G := g * (SPD.shear k * SPD.swapXY)
  have hG : G.val j 1 = 0 := by
    rw [show G.val = g.val * ((SPD.shear k).val * SPD.swapXY.val) from rfl,
        Matrix.mul_apply]
    simp [SPD.val_shear,SPD.swapXY,Fin.sum_univ_two]
    cash [hg j]
  obtain ⟨a,b,θ,hv⟩ := kill h hG
  refine ⟨k,a,b,θ,fun v => ?_⟩
  rw [shear_row, SPD.pull_pull, flat, row_ofRow,SPD.pull_flat]
  exact hv _

theorem chart_J {r : ℝ} (hr : 0 < r) {g : Mat} (hg : Generic g) (i : Fin 2) :
    ∃ k c, ∀ v, log (J r ((flat g v).shear k)) = c + v.1 i + v.2 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,a,b,θ,hv⟩ := chart hg (Ne.symm hj)
  refine ⟨k,log r + b, fun v => ?_⟩
  have h : ((flat g v).shear k).row.mat 0 0 = exp (b+v.1 i) := by
    simpa [SPD.mat_swap, SPD.mat_hv] using
      congrArg (fun row => row.mat 1 1) (hv v)
  apply exp_injective
  rw [exp_log (J_pos hr _),J,h,show ((flat g v).shear k).c = v.2 from rfl]
  simp only [exp_add,exp_log hr]
  cash
