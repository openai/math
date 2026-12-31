module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Shuttle

/-!
# Carrier formula
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

variable {ι : Type}

def Roster.Apart (r : Roster w E ι) (s : Finset ι) := s.SupIndep (fun j => (r.enter j).range)

omit [Tensor N] [Measured N] [TensorMeasured N] in
lemma Roster.Split.apart {r : Roster w E ι} (h : r.Split) (s : Finset ι) : r.Apart s := by
  obtain ⟨p,a,b⟩ := h
  exact Plaid.independent r.enter p a (fun _ _ e => b e)

omit [Tensor N] [Measured N] [TensorMeasured N] in
lemma Roster.apart_one (r : Roster w E ι) (i) : r.Apart {i} :=
  Finset.supIndep_singleton ..

namespace Arc

open Langlands

variable (D) (r : Roster w E ι)

/-- Recipe for union of sectors. -/
def runner (s : Finset ι) := s.sup (D.flag r)

lemma runner_one (i) : D.runner r {i} = D.flag r i := Finset.sup_singleton

abbrev border (j : ι) : Sb (D.purse w ⊗ₒ E) := Sb.tensor ⊤ (r.enter j).range

lemma flag_le (j : ι) (i : (D.Mat w.shape).Emb n) :
    D.flag r j _ i ≤ Sb.tensor ⊤ (D.border r j) := by
  rw [flag,Rule.amplify,wing,border, ← Sb.assoc_push_tensor,Sb.top_tensor_top]
  exact Mor.push_mono _ (Sb.tensor_mono le_top le_rfl)

lemma width_flag (j : ι) (i : (D.Mat w.shape).Emb n) :
    rk (D.flag r j _ i) =
      rk (D.B.patch D.S (r.mat j) i.a) * rk (r.enter j).range := by
  rw [flag, Rule.amplify, wing, rk_iso, Sb.rk_tensor]; rfl

variable {r} {s : Finset ι}

lemma anchored_runner (h : r.Apart s) : D.Anchored (D.runner r s) :=
  .union s _ (D.border r) (D.anchored_flag r) (Plaid.tensor_indep _ h)
    (fun _ _ _ => D.flag_le ..)

lemma width_runner (h : r.Apart s) (i : (D.Mat w.shape).Emb n) :
    rk (D.runner r s _ i) =
      ∑ j ∈ s, rk (D.B.patch D.S (r.mat j) i.a) * rk (r.enter j).range := by
  have t : s.SupIndep fun j => D.flag r j _ i :=
    (Plaid.tensor_indep _ (Plaid.tensor_indep _ h)).antitone_fun (fun _ _ => D.flag_le ..)
  rw [runner,plaid_apply,t.rk_sup (Sb.rk_bot _)]
  simp_rw [width_flag]

end Arc

namespace House.Built

variable [TensorMeasured C] {H : House g V C} (b : H.Built) {r : Roster w E ι} {s : Finset ι}
include b

lemma runnerRecipe (h : r.Apart s) :
    (H.hall w E).view (g.star w) (D.runner r s) = s.sup (H.theater.sector r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (H.hall _ _).bot _
  | @insert j s _ ih =>
    have l : r.Apart s := Finset.SupIndep.subset h (Finset.subset_insert ..)
    rw [Arc.runner, Finset.sup_insert, Finset.sup_insert, ← Arc.runner,
      WindowPane.sup _ _ (D.formula_flag ..) (D.anchored_runner l).formula,
      b.sectorRecipe, ih l]

end House.Built
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
