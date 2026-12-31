module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Regulated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Test

/-!
Mask output formula for an extra charge
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology
open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma hm.bottom (φ : Degree L) (J : CutTilt L) (r : ℝ≥0) (t : ℝ) :
    hm φ t ((r,⊥)::J) = hm φ (t-r) J := by
  rw [hm, φ.add_charges_penalize, hm]
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_capacity, Degree.coe_capacity]
  refine iSup_congr fun x => iSup_congr fun _ => ?_
  rw [Degree.penalize_reward, (φ + J.charges).reward_shift (t-r) t,
    gap, inf_bot_eq, rk_bot]
  ring_nf

lemma hm.switch (φ : Degree L) (J : CutTilt L) (r : ℝ≥0) (t : ℝ) (x y : L) :
    hm φ t ((r,x)::J) ≤ hm φ t ((r,y)::J) + r * gap x y := by
  rw [hm, φ.add_charges_penalize, hm, φ.add_charges_penalize]
  refine Degree.capacity_le _ fun u _ => ?_
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add (Degree.reward_le_capacity _ t (le_top (a := u))) le_rfl)
  rw [Degree.penalize_reward, Degree.penalize_reward, add_assoc, ← EReal.coe_add]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (by linarith [mul_le_mul_of_nonneg_left (gap_triangle u x y) (NNReal.coe_nonneg r)]))

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}

namespace Voice.Regulated
variable {A : Shape} {V : Voice D} (v : V.Regulated)
include v

lemma bottom (hn : D.Green n) (p : V.Air A) (f) (t : ℝ)
    (J : CutTilt (Sb (n.amb ⊗ₒ E))) (r : ℝ≥0) :
    V.bid n p f t ((r,⊥)::J) = V.bid n p f (t-r) J := by
  obtain ⟨P⟩ := v.model hn p f E
  rw [← mul_left_inj' (D.jewel.positive hn).ne', P.cost, P.cost,
    CutTilt.refMap_cons, P.bot, hm.bottom]

lemma switch (hn : D.Green n) (p : V.Air A) (f) (t : ℝ)
    (J : CutTilt (Sb (n.amb ⊗ₒ E))) (r : ℝ≥0)
    {x y} (hx : D.Scope n x) :
    (V.bid n p f t ((r,x)::J) - V.bid n p f t ((r,y)::J)) * D.S.total n ≤ r * gap x y := by
  obtain ⟨P⟩ := v.model hn p f E
  rw [sub_mul, P.cost, P.cost, CutTilt.refMap_cons, CutTilt.refMap_cons, sub_le_iff_le_add']
  have h := hm.switch P.φ (J.refMap P.see) r t (P.see x) (P.see y)
  rw [gap, ← P.inf, P.rank hx, P.rank (inf_le_left.trans hx)] at h
  exact h

lemma emit (J : CutTilt (Rule m E)) (h : J.Uses D.Formula)
    (p : V.Air A) (hp : V.live p = true) (f : A.pos ↪ m.A.pos)
    (k : ℝ) (r : ℝ≥0) :
    ∃ (F : N) (T : Rule m (E ⊗ₒ F)), len N F = r ∧ D.Formula T ∧
    ∀ {n} (i : m.Emb n), D.Green n →
      let b := V.bid n p (f.trans i.a) (E := E)
      let t := k - D.cost n (V.col p) (f.trans i.a)
      let K := J.refMap (fun U => U _ i)
      rk (T _ i) = (b t K - b (t-r) K) * D.S.total n ∧
      ∀ z, D.Scope n z →
        gap (T _ i) (wing z ⊤) = (b t K - b t ((r,z)::K)) * D.S.total n := by
  let a := J.weightSum
  let w := max 1 (max k (a + r))
  have hr : 0 ≤ a ∧ a ≤ a + (r:ℝ) ∧ a + (r:ℝ) ≤ w :=
    ⟨J.weightSum_nonneg, le_add_of_nonneg_right r.prop, le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨x,s⟩ := v.sale p k w hp (le_max_of_le_right (le_max_left ..))
    (zero_lt_one.trans_le (le_max_left ..))
  let u := D.L.window x.stamp a (a+r)
  obtain ⟨K,e,hK⟩ := Folio.lay J
  refine ⟨u.code, _, ?_, (D.test_formula (x.plug f) K (e ▸ h)).push (E ◁ₐ u.map), ?_⟩
  · refine (D.meter.window ⟨s.individual,hr.1,hr.2.1,
      by erw [s.payout]; exact hr.2.2⟩).1.trans ?_
    ring
  intro n i hn
  let g := f.trans i.a
  let F := K.label (fun U => U _ i)
  have ee : J.refMap (fun U => U _ i) = F.fees := by rw [← e, ← Folio.fees_label]
  rw [Rule.push, D.test_apply, ee]
  suffices hg : ∀ z, D.Scope n z →
      gap ((_ ◁ₐ (E ◁ₐ u.map)).push (D.L.run D.S n (x.plug g) F)) (wing z ⊤) =
      (V.bid n p g (k-D.cost n (V.col p) g) F.fees -
        V.bid n p g (k-D.cost n (V.col p) g) ((r,z)::F.fees)) * D.S.total n by
    refine ⟨?_,hg⟩
    have hp := hg ⊥ bot_le
    simp only [wing, Sb.bot_tensor, Mor.push_bot, gap, inf_bot_eq, Sb.rk_bot, sub_zero,
      v.bottom hn] at hp
    exact hp
  intro z hz
  let H := ((a,a+(r:ℝ)),z) :: F
  have fits := hK.label (fun U => U _ i)
  have l : F.Fits w := fits.mono (hr.2.1.trans hr.2.2)
  have l' : Folio.Fits H w := by
    refine ⟨List.forall_mem_cons.mpr ⟨hr,l.1⟩, List.pairwise_cons.mpr ⟨?_,l.2⟩⟩
    exact fun j hj => Set.disjoint_left.mpr fun _ hi hi' =>
      not_le_of_gt hi.1 (hi'.2.trans (fits.1 j hj).2.2)
  have scope : ∀ j ∈ F, D.Scope n j.2 := by
    rw [← Folio.uses_fees, ← ee, CutTilt.uses_refMap]
    exact fun j hj => (h j hj).le n i
  have fees : Folio.fees H = (r,z)::F.fees := by simp [H, Folio.fees_cons]
  rw [← fees, s.quote _ _ hn scope l, s.quote _ _ hn
    (List.forall_mem_cons.mpr ⟨hz,scope⟩) l', ← sub_div, div_mul_cancel₀ _ (D.jewel.positive hn).ne',
    Mor.gap_gc]
  rfl

end Voice.Regulated
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
