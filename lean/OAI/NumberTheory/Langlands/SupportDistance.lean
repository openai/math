module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.Twins

import OAI.NumberTheory.Langlands.WireSys.ActAverage
import OAI.NumberTheory.Langlands.BatchStorage

/-!
# Distance to a support

Choose two moves fixing a tiny region and disjoint elsewhere (twins).
On each wire the rank distance between the two moved versions of a cut
estimates the distance to some cut supported in that tiny region,
provided the rank space on each wire is complete.
The proof uses submodularity and the storage movement axioms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Store

variable {S : Store} {r : S.Region} {m n : S.Move}

theorem Tiny.exists_twins_fix (h : S.Tiny r) :
    ∃ m n, S.Twins r m n ∧ S.Agree r m 1 := by
  obtain ⟨b,c,hb,hc,-,-,hd⟩ := S.bank_top.split
  obtain ⟨m,em,lm,-⟩ := hb.fresh h
  obtain ⟨n,en,ln,-⟩ := hc.fresh h
  refine ⟨m,n,⟨em.trans en.symm,le_antisymm ?_ ?_⟩,em⟩
  · rw [em r le_rfl, one_act]
    exact (inf_le_inf lm ln).trans (by rw [← sup_inf_left, hd.eq_bot, sup_bot_eq])
  · exact le_inf (S.act_le ..) (((em.trans en.symm) r le_rfl).trans_le (S.act_le ..))

theorem Twins.apart (h : S.Twins r m n) {p : S.Region} (hd : Disjoint p r) :
    Disjoint (S.act m p) (S.act n ⊤) := by
  apply disjoint_iff.mpr
  rw [← inf_eq_left.mpr (S.act_le m p), inf_assoc, h.inf]
  exact disjoint_iff.mp (S.act_disjoint m hd)

theorem Twins.adjust (h : S.Twins r m n) {k} (hk : S.Agree r k 1)
    {s} (hs : S.Tiny s) :
    ∃ l, S.Agree s (l * m) (m * k) ∧ S.Agree (S.act n ⊤) l 1 := by
  let p := s ⊓ rᶜ
  have pd : Disjoint p r := disjoint_compl_left.mono_left inf_le_right
  have ps : S.Tiny p := hs.mono inf_le_left
  obtain ⟨j,i,-,ij,hj,-⟩ := S.extend m ps
  let d := m * k * i
  have e (x) (hx : x ≤ p) : S.act d (S.act m x) = S.act m (S.act k x) := by
    rw [← hj x hx]
    unfold d; rw [mul_act, ← S.mul_act i, ij, one_act, mul_act]
  have kd := S.act_disjoint k pd
  rw [hk r le_rfl, one_act] at kd
  obtain ⟨l,-,-,-,el,en⟩ := S.extend d (ps.act m)
  rw [e p le_rfl] at en
  replace en := en.mono (le_compl_iff_disjoint_right.mpr
    ((h.apart pd).sup_left (h.apart kd)).symm)
  refine ⟨l, ?_, en⟩
  have h₁ : S.Agree p (l * m) (m * k) := by
    intro x hx
    rw [mul_act, el _ (S.act_mono _ hx), e x hx, mul_act]
  have h₂ : S.Agree r (l * m) (m * k) := by
    intro x hx
    rw [mul_act, mul_act, hk x hx, one_act, h.agree x hx, en _ (S.act_le ..), one_act]
  exact (h₂.sup h₁).mono (by
    unfold p; rw [sup_inf_left, sup_compl_eq_top, inf_top_eq]
    exact le_sup_right)

end OAI.NumberTheory.Langlands.Store

namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac
variable {K C : Ac.{0}} [Tensor K] [Abel C] [Measured C] {F : AF K C} {S : Store}
  (p : Porthole F) [p.sys.Complete] (c : p.ten.Controller S)
  {r : S.Region} {m n : S.Move}

theorem near_support (h : S.Twins r m n) (hm : S.Agree r m 1) {X} (x : Sb (F X)) :
    ∃ y : Sb (F X), c.Supports r y ∧
      dist (p.tag x) (p.tag y) ≤
        dist (p.tag ((c.run m).wireSb x)) (p.tag ((c.run n).wireSb x)) := by
  let E (k : S.Move) : p.sys.Emb p.sys :=
    { toHom := c.run k
      app_cyl := c.compat k
      rk_app := fun _ => congrArg (· / p.W) (c.sb_run _ _) }
  let op : Storage S (p.sys.pred X) := c.storage X
  let f (y : p.sys.pred X) := dist (E n (p.tag x)) (E m y)
  have cm : Continuous (fun y : p.sys.pred X => E m y) :=
    (Isometry.of_dist_eq (E m).dist_app).continuous
  obtain ⟨y,minimal,invariant⟩ := WireSys.exists_minimizer f
    (continuous_const.dist cm) (fun _ => dist_nonneg) fun a b => by
      unfold f
      rw [(E m).app_sup, (E m).app_inf]
      exact WireSys.submod_dist ..
  have fix {k} (hk : S.Agree r k 1) : E k y = y := by
    refine invariant _ fun z => ?_
    obtain ⟨_,ht,hz⟩ := op.exists_tiny z
    obtain ⟨l,ha,hb⟩ := h.adjust hk ht
    have hx : op.move l (E n (p.tag x)) = E n (p.tag x) :=
      (op.supports_move n (p.tag x)).fix hb
    change dist (E n (p.tag x)) (op.move m (op.move k z)) = _
    rw [← op.move_mul, ← hz ha, op.move_mul]
    exact hx ▸ (E l).dist_app (E n (p.tag x)) (E m z)
  have eq : E m y = E n y := (fix hm).trans (fix (h.agree.symm.trans hm)).symm
  refine ⟨y,h.supports_iff.mpr eq,?_⟩
  specialize minimal (p.tag x)
  unfold f at minimal
  rw [eq,(E n).dist_app,dist_comm (E n (p.tag x))] at minimal
  exact minimal

theorem near_empty_support (h : Disjoint (S.act m ⊤) (S.act n ⊤)) {X} (x : Sb (F X)) :
    ∃ y : Sb (F X), c.Supports ⊥ y ∧
      dist (p.tag x) (p.tag y) ≤
        dist (p.tag ((c.run m).wireSb x)) (p.tag ((c.run n).wireSb x)) := by
  have ha (k) : S.Agree ⊥ m k :=
    fun _ h => by rw [le_bot_iff.mp h, S.act_bot, S.act_bot]
  exact p.near_support c ⟨ha n, by rw [S.act_bot]; exact h.eq_bot⟩ (ha 1) x

end OAI.NumberTheory.Langlands.Porthole
