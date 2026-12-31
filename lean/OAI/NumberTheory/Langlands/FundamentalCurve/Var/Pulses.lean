module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Unlock
public import OAI.NumberTheory.Langlands.Charges

/-!
# Prefix fees for monotone prices
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

/-- Price immediately before. -/
def prior (p : Price n) (t : ℝ) : Fin (n+1) → ℝ := Fin.cases (-t) p

def jump (p : Price n) (t : ℝ) (i : Fin n) := p i - prior p t i.castSucc

def Ascend (p : Price n) (t : ℝ) : Prop := ∀ i, 0 ≤ jump p t i

lemma sales_jump (y : Fin (n+1) → ℝ) (p : Price n) (t : ℝ) :
    Kite.sales y p =
      (∑ i, jump p t i * (y (Fin.last n) - y i.castSucc)) -
      t * (y (Fin.last n) - y 0) := by
  have h := FlagChain.sum_sub_succ (fun i => prior p t i * (y i - y (Fin.last n)))
  rw [sub_self,mul_zero, show prior p t 0 = -t from Fin.cases_zero] at h
  rw [Kite.sales, ← sub_eq_zero]
  rw [sub_sub_eq_add_sub, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine Eq.trans (congrArg (· + _) (Eq.trans ?_ h)) ?_
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [jump,show prior p t i.succ = p i from Fin.cases_succ ..]
    ring
  · ring

lemma ascend {t : ℝ} (m : Monotone p) (h : ∀ i, -t ≤ p i) : Ascend p t := by
  intro i
  rw [jump,sub_nonneg]
  generalize e : i.castSucc = j
  cases j using Fin.cases with
  | zero => simpa [prior] using h i
  | succ j =>
    have k : j ≤ i := Fin.castSucc_le_castSucc_iff.mp (by rw [e]; exact Fin.castSucc_lt_succ.le)
    simpa [prior] using m k

lemma ascend_box (hp : Box R p) {t : ℝ} (h : R ≤ t) : Ascend p t :=
  ascend hp.1 (fun i => (neg_le_neg h).trans (abs_le.mp (box_cost hp i)).1)

lemma jump_total (hp : Box R p) (hR : 0 ≤ R) :
    ∑ i, jump p R i ≤ 2*R := by
  have h := FlagChain.sum_sub_succ (prior p R)
  simp only [prior,Fin.cases_succ,Fin.cases_zero] at h
  unfold jump prior; rw [h]
  have b : prior p R (Fin.last n) ≤ R := by
    cases Fin.last n using Fin.cases with
    | zero => simp only [prior,Fin.cases_zero]; linarith
    | succ i => simpa [prior] using (abs_le.mp (box_cost hp i)).2
  unfold prior at b; linarith

variable {S S' : Type}
open scoped NNReal

def pulses (Y : Fin (n+1) → S) (p : Price n) (t : ℝ) : CutTilt S :=
  (Finset.univ (α := Fin n)).toList.map (fun i => ((jump p t i).toNNReal, Y i.castSucc))

lemma pulses_uses {t : ℝ} (Y : Fin (n+1) → S) (P : S → Prop)
    (h : ∀ k, P (Y k)) : (pulses Y p t).Uses P := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  exact h _

lemma pulses_map (Y : Fin (n+1) → S) (t : ℝ) (f : S → S') :
    (pulses Y p t).refMap f = pulses (f ∘ Y) p t := by
  rw [CutTilt.refMap,pulses,List.map_map]; rfl

lemma pulses_small (hp : Box R p) (hR : 0 ≤ R) (Y : Fin (n+1) → S) :
    (pulses Y p R).weightSum ≤ 2*R := by
  rw [CutTilt.weightSum,pulses,List.map_map,Finset.sum_map_toList]
  refine le_trans (le_of_eq ?_) (jump_total hp hR)
  exact Finset.sum_congr rfl fun i _ => Real.coe_toNNReal _ (ascend_box hp le_rfl i)

lemma Flag_charge (G : FlagChain L n) (u : L) :
    G.charge p u = Kite.sales (fun k => rk (u ⊓ G.cut k)) p := by
  simp only [FlagChain.charge,G.rk_cut_cell]
  rfl

lemma pulse_charge [CutOK L] (G : FlagChain L n) {t : ℝ} (h : Ascend p t) (u : L) :
    G.charge p u = (pulses G.cut p t).charge u - t * rk u := by
  rw [Flag_charge,sales_jump _ _ t, G.cut_last, G.cut_zero,
    inf_top_eq,inf_bot_eq,rk_bot,sub_zero]
  rw [CutTilt.charge,pulses,List.map_map,Finset.sum_map_toList]
  congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp_apply,Real.coe_toNNReal _ (h i),gap]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
