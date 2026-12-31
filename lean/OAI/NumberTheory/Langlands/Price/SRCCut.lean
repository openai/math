module

public import OAI.NumberTheory.Langlands.Price.SRC

/-!
# Convergence of cuts

With the profile theorem available no separate cost estimate is needed:
the two pieces have finite profile; their profile colimits must form a cut;
rank addition then forces convergence of both ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {X Y Z A B : Diag seq D} {a : X ⟶ A} {b : Y ⟶ B}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {p : ℝ}

lemma ProfileConv.low (ha : P.ProfileConv a)
    (h : ∀ q > p, ∀ᶠ i : ℕ in atTop, P.Low q (X.ob i)) (j : ℕ) : P.Low p (A.ob j) := by
  refine P.low_iff_r.mpr (fun q k => le_antisymm ((ha.cap_iff j).mp ?_) (P.r_nonneg ..))
  refine cap_of_frequently (fun w hw => Eventually.frequently ?_)
  filter_upwards [h q k] with i hi using (P.r_low hi).trans_lt hw

lemma ProfileConv.high (ha : P.ProfileConv a) (dc : P.DirectComplete)
    (h : ∀ i, P.High p (X.ob i)) (j : ℕ) : P.High p (A.ob j) :=
  P.colim_high (ha.isColim dc) h j

lemma ProfileConv.ge (ha : P.ProfileConv a)
    (h : ∀ q < p, ∀ᶠ i : ℕ in atTop, P.Ge q (X.ob i)) (j : ℕ) : P.Ge p (A.ob j) := by
  refine P.ge_iff_r.mpr (fun q k => le_antisymm ((ha.cap_iff j).mp ?_) (P.r_nonneg ..))
  refine cap_of_frequently (fun w hw => Eventually.frequently ?_)
  filter_upwards [h _ k] with i hi using (P.r_ge hi).trans_lt hw

lemma SRC.cut (hb : P.SRC b) (dc : P.DirectComplete)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 p)) (hp : ∀ i, p ≤ θ i)
    (t : (seq ⤇ D).triCat.tri f g)
    (cuts : ∀ i, P.High (θ i) (X.ob i) ∧ P.Low (θ i) (Z.ob i)) :
    ∃ A C, ∃ a : X ⟶ A, ∃ c : Z ⟶ C, ∃ u : A ⟶ B, ∃ v : B ⟶ C,
      P.SRC a ∧ P.SRC c ∧
      f ≫ b = a ≫ u ∧ g ≫ c = b ≫ v ∧ (seq ⤇ D).triCat.tri u v ∧
      (∀ i, P.High p (A.ob i) ∧ P.Low p (C.ob i)) := by
  have fx := (hb.profile.finite.cut ⟨t.ext,fun i => ⟨_,cuts i⟩⟩).1
  obtain ⟨A,a,ha⟩ := fx.exists_conv dc
  obtain ⟨C,u,v,c,k,k₁,k₂,hc⟩ := ProfileConv.triangle dc ha hb.profile t
  have hi := ha.high dc (fun i => P.high_mono (cuts i).1 (hp i))
  have lo : ∀ j : ℕ, P.Low p (C.ob j) := by
    apply hc.low
    intro q hq
    filter_upwards [hθ.eventually (gt_mem_nhds hq)] with i h using P.low_mono (cuts i).2 h.le
  have add (r : ℝ) (i) := P.r_split r (show P.IsCut (θ i) _ _ _ from
    ⟨(cuts i).1,(cuts i).2,(t.vertex i).ext⟩)
  have add₀ (r : ℝ) := P.r_split r (show P.IsCut p _ _ _ from
    ⟨hi 0,lo 0,(k.vertex 0).ext⟩)
  refine ⟨A,C,a,c,u,v,ha.to_src 0 ?_,hc.to_src 0 ?_,k₁,k₂,k,fun i => ⟨hi i,lo i⟩⟩
  · intro r w hw
    have T := (hb.r r 0).sub (hc.leg_rk r 0)
    rw [add₀, add_sub_cancel_right] at T
    filter_upwards [T.eventually (gt_mem_nhds hw)] with i h
    refine lt_of_le_of_lt ?_ h
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (P.rk_le_source ..)).trans_eq (add r i).symm)
  · intro r w hw
    have T := (hb.r r 0).sub (ha.leg_rk r 0)
    rw [add₀, add_sub_cancel_left] at T
    filter_upwards [T.eventually (gt_mem_nhds hw)] with i h
    refine lt_of_le_of_lt ?_ h
    exact le_sub_iff_add_le'.mpr ((add_le_add (P.rk_le_source ..) le_rfl).trans_eq (add r i).symm)

end OAI.NumberTheory.Langlands.Price
