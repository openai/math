module

public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.AFBasic
public import Mathlib.Data.EReal.Operations

/-!
# Degree estimates for integral arrows

The projection inequality for cuts in a sum is immediate from supermodularity.
Equality propagates to subcuts between kernel and domain. Applied to graphs, it
yields a determinant inequality for integral arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd
open scoped Ac
open bip

variable {G : Ac} [Abel G] (P : ProtoAdd G) {X Y : G} (x : P.Sym X) (y : P.Sym Y)

theorem cancellable {U : Sb X} (hU : P.d x U ≠ ⊥) :
    AddLECancellable (P.d x U) := by
  rw [← EReal.coe_toReal (P.d_ne_top _ _) hU]
  exact EReal.addLECancellable_coe _

@[simp] theorem coe_deg : (P.deg x : EReal) = P.d x ⊤ :=
  EReal.coe_toReal (P.d_ne_top _ _) (P.d_top_ne_bot _)

theorem d_plus_top : P.d (P.plus x y) ⊤ = P.d x ⊤ + P.d y ⊤ := by
  rw [← Sb.prod_top_top, d_plus]

@[simp] theorem deg_plus : P.deg (P.plus x y) = P.deg x + P.deg y := by
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, coe_deg, coe_deg, coe_deg, d_plus_top]

@[simp] theorem d_inl (U : Sb X) : P.d (P.plus x y) (inl.push U) = P.d x U := by
  have he : inl.push U = U.prod (⊥ : Sb Y) := by
    apply eq_of_forall_ge_iff
    simp [Mor.push_le_iff, Sb.prod_le]
  rw [he, d_plus, d_bot, add_zero]

@[simp] theorem d_inr (V : Sb Y) : P.d (P.plus x y) (inr.push V) = P.d y V := by
  have he : inr.push V = (⊥ : Sb X).prod V := by
    apply eq_of_forall_ge_iff
    simp [Mor.push_le_iff, Sb.prod_le]
  rw [he, d_plus, d_bot, zero_add]

/-- Determinant inequality for generic subobjects. -/
def Det (f : Mor X Y) : Prop :=
  ∀ U V, P.d x U + P.d y V ≤ P.d y (f.push U ⊔ V) + P.d x (U ⊓ f.pull V)

theorem det_of_pull (f : Mor X Y) (a : ℝ)
    (h : ∀ V, P.d x (f.pull V) = P.d y V + a) :
    P.Det x y f := by
  intro U V
  have he := P.d_super x U (f.pull V)
  rw [h, ← add_assoc, ← f.pull_sup_push, h, add_right_comm (P.d y (_ ⊔ _)) ↑a,
    (EReal.addLECancellable_coe a).add_le_add_iff_right] at he
  exact he

theorem det_fst : P.Det (P.plus x y) x fst := by
  refine P.det_of_pull _ _ _ (P.deg y) (fun U => ?_)
  simpa [Sb.prod] using P.d_plus x y U ⊤

theorem det_snd : P.Det (P.plus x y) y snd := by
  refine P.det_of_pull _ _ _ (P.deg x) (fun V => ?_)
  rw [add_comm]
  simpa [Sb.prod] using P.d_plus x y ⊤ V

namespace Det

variable {P x y} {f : Mor X Y}

theorem push (h : P.Det x y f) (U : Sb X) :
    P.d x U ≤ P.d y (f.push U) + P.d x (U ⊓ f.ker) := by
  simpa using h U ⊥

theorem restrict (h : P.Det x y f) {U : Sb X} (hu : P.d x U ≠ ⊥)
    (he : P.d x U = P.d y (f.push U) + P.d x (U ⊓ f.ker))
    {V : Sb Y} (hv : V ≤ f.push U) :
    P.d x (U ⊓ f.pull V) = P.d y V + P.d x (U ⊓ f.ker) := by
  apply le_antisymm
  · refine (h.push _).trans ?_
    rw [f.push_inf_pull, inf_eq_right.mpr hv, inf_assoc, inf_eq_right.mpr (f.ker_le_pull V)]
  · have h' := h U V
    rw [he] at hu h'
    have hc := P.cancellable y (EReal.add_ne_bot_iff.mp hu).1
    rw [sup_eq_left.mpr hv, add_assoc, hc.add_le_add_iff_left] at h'
    rwa [add_comm]

end Det

theorem d_inf_ker_fst (W : Sb (bip X Y)) :
    P.d (P.plus x y) (W ⊓ fst.ker) = P.d y (inr.pull W) := by
  rw [← (short_inr X Y).exact.range, ← Mor.push_pull, d_inr]

theorem d_inf_ker_snd (W : Sb (bip X Y)) :
    P.d (P.plus x y) (W ⊓ snd.ker) = P.d x (inl.pull W) := by
  rw [← (short_inl X Y).exact.range, ← Mor.push_pull, d_inl]

theorem bound_left (W : Sb (bip X Y)) :
    P.d (P.plus x y) W ≤ P.d x (fst.push W) + P.d y (inr.pull W) := by
  rw [← P.d_inf_ker_fst x y]
  exact (P.det_fst x y).push W

theorem bound_right (W : Sb (bip X Y)) :
    P.d (P.plus x y) W ≤ P.d y (snd.push W) + P.d x (inl.pull W) := by
  rw [← P.d_inf_ker_snd x y]
  exact (P.det_snd x y).push W

theorem restrict_left {W : Sb (bip X Y)} (hr : P.d (P.plus x y) W ≠ ⊥)
    (he : P.d (P.plus x y) W = P.d x (fst.push W) + P.d y (inr.pull W))
    {U : Sb X} (hu : U ≤ fst.push W) :
    P.d (P.plus x y) (W ⊓ fst.pull U) = P.d x U + P.d y (inr.pull W) := by
  rw [← P.d_inf_ker_fst x y] at he ⊢
  exact (P.det_fst x y).restrict hr he hu

theorem restrict_right {W : Sb (bip X Y)} (hr : P.d (P.plus x y) W ≠ ⊥)
    (he : P.d (P.plus x y) W = P.d y (snd.push W) + P.d x (inl.pull W))
    {V : Sb Y} (hv : V ≤ snd.push W) :
    P.d (P.plus x y) (W ⊓ snd.pull V) = P.d y V + P.d x (inl.pull W) := by
  rw [← P.d_inf_ker_snd x y] at he ⊢
  exact (P.det_snd x y).restrict hr he hv

theorem fst_push_graph (f : Mor X Y) : fst.push f.graph = ⊤ := by
  rw [← range_graph, ← Mor.range_seq, lift_fst, Mor.range_aid]

theorem inr_pull_graph (f : Mor X Y) : inr.pull f.graph = ⊥ := by
  ext t; simp [eq_comm]

theorem d_graph_le (f : Mor X Y) :
    P.d (P.plus x y) f.graph ≤ P.d x ⊤ := by
  simpa only [fst_push_graph, inr_pull_graph, d_bot, add_zero] using P.bound_left x y f.graph

namespace Intg

variable {P x y} {f : Mor X Y}

theorem graph (h : P.Intg x y f) :
    P.d (P.plus x y) f.graph = P.d x ⊤ :=
  le_antisymm (P.d_graph_le ..) h

theorem rat (h : P.Intg x y f) : P.d (P.plus x y) f.graph ≠ ⊥ :=
  h.graph.trans_ne (P.d_top_ne_bot _)

theorem graph_push (h : P.Intg x y f) (U : Sb X) :
    P.d (P.plus x y) ((lift (aid X) f).push U) = P.d x U := by
  have he := P.restrict_left x y h.rat
    (by rw [fst_push_graph, inr_pull_graph, d_bot, add_zero, h.graph])
    (U := U) (by rw [fst_push_graph]; exact le_top)
  rw [inr_pull_graph, d_bot, add_zero, ← range_graph, inf_comm, ← Mor.push_pull,
    ← Mor.seq_pull, lift_fst, Mor.aid_pull] at he
  exact he

theorem det (h : P.Intg x y f) : P.Det x y f := by
  intro U V
  have he := P.det_snd x y ((lift (aid X) f).push U) V
  rw [h.graph_push, ← Mor.seq_push, ← Mor.push_inf_pull, h.graph_push,
    ← Mor.seq_pull, lift_snd] at he
  exact he

theorem push (h : P.Intg x y f) (U : Sb X) :
    P.d x U ≤ P.d y (f.push U) + P.d x (U ⊓ f.ker) :=
  h.det.push U

theorem total (h : P.Intg x y f) :
    P.d x ⊤ ≤ P.d y f.range + P.d x f.ker := by
  simpa using h.push ⊤

theorem endpoints (h : P.Intg x y f) :
    P.d y f.range ≠ ⊥ ∧ P.d x f.ker ≠ ⊥ :=
  EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot (P.d_top_ne_bot x) h.total)

theorem le_push (h : P.Intg x y f) {U : Sb X} (hu : U ⊓ f.ker = ⊥) :
    P.d x U ≤ P.d y (f.push U) := by
  simpa only [hu, d_bot, add_zero] using h.push U

theorem le_push_monic (h : P.Intg x y f) (hf : f.Monic) (U : Sb X) :
    P.d x U ≤ P.d y (f.push U) :=
  h.le_push (by rw [hf.ker, inf_bot_eq])

theorem pull (h : P.Intg x y f) (V : Sb Y) :
    P.d x ⊤ + P.d y V ≤ P.d y (f.range ⊔ V) + P.d x (f.pull V) := by
  simpa using h.det ⊤ V

end Intg

/-- Integral with equal image and coimage degree. -/
structure Strict (f : Mor X Y) : Prop where
  intg : P.Intg x y f
  total : P.d x ⊤ = P.d y f.range + P.d x f.ker

namespace Strict

variable {P x y} {f : Mor X Y}

theorem pull (h : P.Strict x y f) {V : Sb Y} (hv : V ≤ f.range) :
    P.d x (f.pull V) = P.d y V + P.d x f.ker := by
  simpa using h.intg.det.restrict (P.d_top_ne_bot _) (by simpa using h.total)
    (by simpa using hv)

theorem push (h : P.Strict x y f) {U : Sb X} (hu : f.ker ≤ U) :
    P.d x U = P.d y (f.push U) + P.d x f.ker := by
  rw [← h.pull (f.push_le_range _), f.pull_push, sup_eq_left.mpr hu]

theorem pull_all (h : P.Strict x y f) (hf : f.Epic) (V : Sb Y) :
    P.d x (f.pull V) = P.d y V + P.d x f.ker :=
  h.pull (by rw [hf.range]; exact le_top)

theorem push_all (h : P.Strict x y f) (hf : f.Monic) (U : Sb X) :
    P.d y (f.push U) = P.d x U := by
  rw [h.push (U := U) (by rw [hf.ker]; exact bot_le), hf.ker, d_bot, add_zero]

end Strict

theorem swap_graph (e : IsoA X Y) :
    (swap X Y).hom.push e.hom.graph = e.inv.graph := by
  rw [IsoA.push_eq_pull]
  ext p
  simp only [Mor.mem_pull, swap, lift_apply, Mor.mem_graph, fst_pair, snd_pair]
  constructor <;> intro h <;> simp [← h]

variable {P x y} {e : IsoA X Y}

theorem Intg.respects (h : P.Intg x y e.hom) (hd : P.d y ⊤ ≤ P.d x ⊤) :
    P.Respects x y e := by
  refine ⟨h, ?_⟩
  rw [Intg, ← swap_graph, P.d_swap, h.graph]
  exact hd

theorem Strict.respects (h : P.Strict x y e.hom) :
    P.Respects x y e :=
  h.intg.respects (by rw [h.total, e.hom_monic.ker, e.hom_epic.range, d_bot, add_zero])

theorem Respects.d (h : P.Respects x y e) (U : Sb X) :
    P.d y (e.hom.push U) = P.d x U := by
  apply le_antisymm _ (h.1.le_push_monic e.hom_monic _)
  refine (h.2.le_push_monic e.inv_monic _).trans ?_
  rw [← Mor.seq_push, e.hom_inv, Mor.aid_push]

theorem Respects.total (h : P.Respects x y e) : P.d y ⊤ = P.d x ⊤ := by
  simpa [e.hom_epic.range] using h.d ⊤

theorem Respects.strict (h : P.Respects x y e) : P.Strict x y e.hom where
  intg := h.1
  total := by rw [e.hom_monic.ker, e.hom_epic.range, d_bot, add_zero, h.total]

theorem Respects.symm (h : P.Respects x y e) : P.Respects y x e.symm := ⟨h.2,h.1⟩

end OAI.NumberTheory.Langlands.ProtoAdd
