module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
Preparing unshifted A chart data from Var sector accounting.
Crucial: the matching means have scalar blocks. Thus at scalar
probes, the matrix trace-square subtraction in the cost
gives exactly the scalar correction required in the joint Euler.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

namespace Shuttle

open CategoryTheory.Langlands

section

theorem mean_center (M : ModeAlg) (m : Matching w) (i j) :
    ∃ t : ℝ, m.mean M i j = t • 1 ∧ m.mean M j i = t • 1 := by
  induction m with
  | unit => cases i
  | pair x y =>
    change ∃ t : ℝ, Matching.pairMean M x y i j = t • 1 ∧
      Matching.pairMean M x y j i = t • 1
    rcases i with (_|_) <;> rcases j with (_|_) <;>
      simp [Matching.pairMean,smul_smul] <;> exact ⟨_,rfl⟩
  | join _ _ a b =>
    rcases i with (i|i) <;> rcases j with (j|j)
    · exact a i j
    · exact ⟨0,(zero_smul ℝ _).symm,(zero_smul ℝ _).symm⟩
    · exact ⟨0,(zero_smul ℝ _).symm,(zero_smul ℝ _).symm⟩
    · exact b i j
  | reindex _ e h => exact h (e.equiv.symm i) (e.equiv.symm j)

lemma mean_herm (M : ModeAlg) (m : Matching w) : (m.mean M).IsHermitian := by
  ext i j : 1
  obtain ⟨_,a,b⟩ := mean_center M m i j
  simp [a,b]

lemma mean_mix (M : ModeAlg) (m : Matching w) (x y : w.pos → ℝ) :
    let z := M.mix (m.mean M) (fun j => x j • 1) (fun j => y j • 1)
    M.normSq z = M.theta z ^ 2 := by
  intro z
  have c : z = M.theta z • 1 := by
    simp only [z,ModeAlg.mix,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨_,a,_⟩ := mean_center M m i j
    simp [a,smul_smul]
  rw [ModeAlg.normSq,c]
  simp [sq,smul_smul]

end

variable (H : Shuttle r J)
variable (ι : w.pos ↪ J)

section

variable (sq : ∀ v, H.ξ (probe 0 v) = M.square (fun j => v (ι j) • 1))

include sq

lemma slope_mix (b : σ) (x y) :
    H.slope b (mix 0 x y) = M.theta (M.mix ((r.mat b).mean M)
      (fun j => x (ι j) • 1) (fun j => y (ι j) • 1)) := by
  let l := fun v : J → ℝ => (fun j => v (ι j) • 1 : M.Probe w.pos)
  have hl : l (x + y) = l x + l y := by funext; simp [l,add_smul]
  rw [slope,LinearMap.comp_apply,mix_polar,map_smul,map_sub,map_sub,sq,sq,sq]
  dsimp only [l] at hl
  rw [hl,M.square_add]

  rw [map_smul,map_sub,map_sub,map_add,map_add,map_add,M.eval_dyad,M.eval_dyad]
  have g (g : M.Sq w.pos) (h : g.IsHermitian) u v :
      M.theta (M.mix g u v) = M.theta (M.mix g v u) := by
    rw [← M.theta_star,M.star_mix,h.eq]
  rw [g _ (mean_herm M _),smul_eq_mul]
  ring

variable (onlyA : ∀ x, H.ξ (focus 0 x) = H.ξ x)
include onlyA

lemma cost (s : σ) (a b : Fin 2) (x y) :
    M.cost ((r.mat s).mean M) (H.ξ (probe a x)) (H.ξ (probe b y)) =
      H.slope s (probe a x) * H.slope s (probe b y) -
        (if a=b then coeff M a * (H.slope s (mix a x y) * H.slope s (mix a x y)) else 0) := by
  by_cases ha : 0 = a
  swap
  · have z v : H.ξ (probe a v) = 0 := by rw [← onlyA,focus_probe_of_ne ha,map_zero]
    simp [z,slope,mix_polar,ModeAlg.cost]
  subst a
  by_cases hb : 0 = b
  swap
  · have z v : H.ξ (probe b v) = 0 := by rw [← onlyA,focus_probe_of_ne hb,map_zero]
    simp [z,hb,slope,ModeAlg.cost]
  subst b
  rw [ite_eq_left rfl,H.slope_mix ι sq]
  simp only [slope,LinearMap.comp_apply,sq]
  rw [M.cost_square (mean_herm M _),mean_mix M _ (fun j => x (ι j)) (fun j => y (ι j))]
  simp [coeff,pow_two]

lemma euler [TensorRightExact C] [Nonempty w.pos]
    (hr : r.Valid) (a b : Fin 2) (x y) :
    S.euler r.roster (H.ξ (probe a x)) (H.ξ (probe b y)) =
      Lift.due (coeff M) X H.slope (probe a x) (probe b y) := by
  have rank (s : σ) : (len C).sb (S.sector r.roster s) = len C (X s) := by
    have he : r.sheet.inc.push (r.sheet.sector s) = S.sector r.roster s :=
      hr.sheet.push_sector s
    erw [← he,(len C).sb_push_monic hr.sheet.monic]
    exact hr.rk_sector s
  unfold Stage.euler
  simp_rw [rank]
  simp only [Roots.roster]
  simp only [Lift.due,Form.sub_app,Lift.cov_apply,cross_probe]
  simp_rw [H.cost ι sq onlyA]

  split
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

end

variable [Abel N] [Measured N] [TensorExact C] [Nonempty w.pos]
variable (L : S.Laws) (hr : r.Valid)
variable (reg : H.a.reg = r.Regular)
variable (price : ∀ u x, H.a.deg u x = M.eval (r.g u) (H.ξ x))
include L hr reg price

theorem semi (pos : ∀ x ∈ tests J, M.PSD (H.ξ x)) : H.a.Semi H.slope := by
  intro s u hu hv x hx
  rw [price,mul_comm]
  rw [← hr.sheet_sector] at hu
  have le : r.sheet.inc.push u ≤ S.sector r.roster s :=
    (r.sheet.inc.push_mono hu).trans_eq (hr.sheet.push_sector s)
  have rank : rk (r.sheet.inc.push u) = rk u := (len C).sb_push_monic hr.sheet.monic u
  rw [← rank]
  rw [reg] at hv
  exact L.sector_semistable r.roster s hv le (pos x hx)

theorem sectors : H.a.Sectors H.slope where
  reg A := by
    classical
    have he : A.toFinset.sup r.sheet.sector = _ := hr.sup_sector A.toFinset
    rw [Set.coe_toFinset] at he
    rw [reg,← he]
    exact Sheet.Valid.reg_sup_family L _ (hr.sheet.reg_sector L)
  value A x := by
    classical
    have he : A.toFinset.sup r.sheet.sector = _ := hr.sup_sector A.toFinset
    rw [Set.coe_toFinset] at he
    have eq : r.g (Sb.face X A) = ∑ s ∈ A.toFinset, len C (X s) • (r.mat s).mean M := by
      rw [← he]
      refine (hr.sheet.g_sup_separate L A.toFinset (fun _ => le_rfl) (hr.sheet.reg_sector L)).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      erw [hr.sheet.g_sector L,hr.rk_sector]
      rfl
    have toe : A.toFinset = Finset.univ.filter (· ∈ A) := by ext; simp
    rw [price,eq,M.sum_eval,LinearMap.sum_apply,toe,Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ A; swap
    · simp [hs]
    rw [ite_eq_left hs,Set.indicator_of_mem hs]
    rw [M.smul_eval]
    rw [mul_comm]
    rfl
