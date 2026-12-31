module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.SwapMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Step.BeatRender
import OAI.NumberTheory.Langlands.LatticeModifications.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc

/-!
# Stability of square voltage offsets

Direct calculation of one low-block determinant. We need all four corners
compared. Use the meromorphic swap identity for independence of actual
frames. Then one can compare determinants modulo depth, including taking
their valuations even for varying tags; a crude explicit depth suffices.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

open _root_.OAI.NumberTheory.Langlands.Witt


variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p] {s : ℝ}
  {γ α γ' α' : Tag p K}

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

omit [CompleteSpace K] in
private lemma tag_close (h : α.α - α'.α ∈ Tags.integralDepth p K s) :
    ‖α.mer - α'.mer‖ ≤ Real.exp (-s) := by
  rwa [Tags.mem_integralDepth_iff_mer,map_sub] at h

private lemma stable [IsAlgClosed K] {z z' : A}
    (ha : α.α - α'.α ∈ Tags.integralDepth p K s) (hz : z - z' ∈ Tags.integralDepth p K s)
    (high : Real.exp (-s) < ‖Untilt.eval α.primitive z‖) :
    ‖Untilt.eval α.primitive z‖ = ‖Untilt.eval α'.primitive z'‖ := by
  have low : ‖α.mer - α'.mer‖ * ‖WB.of z‖ < ‖α.theta (WB.of z)‖ := by
    rw [α.theta_of]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (WB.norm_of_le_one _)).trans
      (tag_close ha)).trans_lt high
  have eq := Tag.norm_theta_stable _ low
  rw [Tags.mem_integralDepth_iff_mer,map_sub] at hz
  have lt : ‖α'.theta (WB.of z) + -(α'.theta (WB.of z'))‖ < ‖α'.theta (WB.of z)‖ := by
    rw [eq,α.theta_of,← sub_eq_add_neg,← map_sub]
    exact ((α'.norm_theta_le _).trans hz).trans_lt high
  have := IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt.trans_le (le_max_left ..))
  rw [eq,norm_neg,α.theta_of,α'.theta_of] at this
  exact this

variable {x y : Step n E} {d d' : Square n E (WittVector p (unitBall K))}
  {t : unitBall K} (hs : Separates γ α t) (h : n * (-Real.log ‖t‖) < s)

include hs h in
private lemma high_low (hd : d.Valid x y γ.α α.α) :
    0 < s ∧ Real.exp (-s) < ‖Untilt.eval α.primitive γ.α‖ ∧
      Real.exp (-s) <
        ‖Untilt.eval α.primitive (y.block y.factor false (d.K x γ.α)).det‖ := by
  obtain ⟨ht,hγ⟩ := separates_eval_iff.mp hs.symm
  have lt : Real.exp (-s) < ‖t‖^n := by
    rwa [← Real.exp_log (norm_pos_iff.mpr ht), ← Real.exp_nat_mul, Real.exp_lt_exp,
      neg_lt,← mul_neg]
  have tn : ‖t‖^n ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg _) t.2
    (x.rank_pos.trans_le x.rank_le).ne'

  refine ⟨neg_neg_iff_pos.mp (Real.exp_lt_one_iff.mp
    (lt.trans_le (tn.trans t.2))),lt.trans_le (tn.trans hγ),lt.trans_le ?_⟩
  let f := Untilt.eval α.primitive
  have eq := congrArg norm <| (hd.across α.regular).map_det_block_mul
    (hd.across' γ.regular α.regular) (f := f) (Untilt.eval_self _) y.factor false
  rw [K_mul_K', Step.block_smul, Step.block_one, Matrix.det_smul, Matrix.det_one,
    mul_one, map_pow, norm_pow, norm_mul] at eq
  have card : Fintype.card (y.BlockIdx y.factor false) ≤ n :=
    (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  refine (pow_le_pow_of_le_one (norm_nonneg _) t.2 card).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hγ _).trans ?_)
  rw [eq]
  exact mul_le_of_le_one_right (norm_nonneg _) (f _).2


variable {X Y Z V X' Y' Z' V' :
  Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

include hs in
private lemma independent [IsAlgClosed K] [SwapAPI]
    (hd : d.Wraps x y γ α X Y Z V) (hd' : d'.Wraps x y γ α X Y Z V) :
    d.offset x y γ α = d'.offset x y γ α := by
  obtain ⟨S,hS⟩ := SwapAPI.good x y hs le_rfl
  obtain ⟨f,g,_,_,w⟩ := hd.frames
  have hf : x.Renders γ (Gauge.map MF.of f) X Y :=
    w.fsrc ▸ w.fdst ▸ Step.renders_of ..
  have hg : y.Renders α (Gauge.map MF.of g) Y Z :=
    w.gsrc ▸ w.gdst ▸ Step.renders_of ..
  exact add_left_cancel ((hS.wraps hd hf hg).2.2.1.symm.trans (hS.wraps hd' hf hg).2.2.1)

variable {f g u v f' g' u' v' : Gauge n E (Witt.Frame p K)}
  (hγ : γ.α - γ'.α ∈ Tags.integralDepth p K s)
  (hα : α.α - α'.α ∈ Tags.integralDepth p K s)

include hγ in
omit [CompleteSpace K] in
private lemma k_close
    (hw : d.WrapFrames x y γ α X Y Z V f g u v)
    (hw' : d'.WrapFrames x y γ' α' X' Y' Z' V' f' g' u' v')
    (hf : Gauge.Congr (Tags.depth p K s) f f') (hg : Gauge.Congr (Tags.depth p K s) g g')
    (hu : Gauge.Congr (Tags.depth p K s) u u') :
    (y.block y.factor false (d.K x γ.α)).det - (y.block y.factor false (d'.K x γ'.α)).det ∈
      Tags.integralDepth p K s := by

  have diag : Gauge.Congr (Tags.depth p K s) (x.diag γ.z) (x.diag γ'.z) := by
    rw [Gauge.congr_depth_iff_mer,Step.map_diag,Step.map_diag,γ.of_z,γ'.of_z]
    exact Step.agrees_diag x (tag_close hγ)
  rw [← hw.sleeve.g, ← hw'.sleeve.g] at hg
  rw [← hw.sleeve.a, ← hw'.sleeve.a] at hu
  have c := (hf.mul diag).inv.mul hg
  have a := hf.inv.mul hu
  rw [inv_mul_cancel_left,inv_mul_cancel_left,Gauge.congr_map,Tags.comap_depth] at a c
  rw [← Ideal.Quotient.eq, RingHom.map_det,RingHom.map_det,
    ← Step.block_map, ← Step.block_map]
  unfold Gauge.Congr at a c
  simp only [Square.K, map_mul, ← Gauge.matrix_map, Step.map_shrink,map_inv, a, c,
    Ideal.Quotient.eq.mpr hγ]


public lemma Wraps.offset_close [IsAlgClosed K] [SwapAPI]
    (hd : d.Wraps x y γ α X Y Z V) (hd' : d'.Wraps x y γ' α' X' Y' Z' V')
    (sep : Separates γ α t) (hi : n * (-Real.log ‖t‖) < s)
    (hγ : γ.α - γ'.α ∈ Tags.integralDepth p K s)
    (hα : α.α - α'.α ∈ Tags.integralDepth p K s)
    (hX : Coset.Close (Tags.depth p K s) X X') (hY : Coset.Close (Tags.depth p K s) Y Y')
    (hZ : Coset.Close (Tags.depth p K s) Z Z') (hV : Coset.Close (Tags.depth p K s) V V') :
    d.offset x y γ α = d'.offset x y γ' α' := by
  obtain ⟨_,_,_,v,w⟩ := hd.frames
  obtain ⟨f',g',u',_,w'⟩ := hd'.frames
  obtain ⟨pos,hg,-⟩ := high_low sep hi hd.valid
  have cγ : ‖γ'.mer - γ.mer‖ ≤ Real.exp (-s) := by rw [norm_sub_rev]; exact tag_close hγ
  have cα : ‖α'.mer - α.mer‖ ≤ Real.exp (-s) := by rw [norm_sub_rev]; exact tag_close hα

  obtain ⟨f,hf,f₁,f₂⟩ := Step.adapt_close (s := x) (x := f') ⟨_,w.fsrc,w.fdst⟩ pos cγ
    (w'.fsrc.symm ▸ hX.symm) (w'.fdst.symm ▸ hY.symm)
  obtain ⟨g,hg',g₁,g₂⟩ := Step.adapt_close (s := y) (x := g') ⟨_,w.gsrc,w.gdst⟩ pos cα
    (w'.gsrc.symm ▸ hY.symm) (w'.gdst.symm ▸ hZ.symm)
  obtain ⟨u,hu,u₁,u₂⟩ := Step.adapt_close (s := y) (x := u') ⟨_,w.usrc,w.udst⟩ pos cα
    (w'.usrc.symm ▸ hX.symm) (w'.udst.symm ▸ hV.symm)
  obtain ⟨e,he⟩ := exists_sleeve (f₂.trans g₁.symm) (f₁.trans u₁.symm)
    (u₂.trans w.vsrc.symm) (w.vdst.trans g₂.symm)
  have we : e.WrapFrames x y γ α X Y Z V f g u v :=
    ⟨he,f₁,f₂,g₁,g₂,u₁,u₂,w.vsrc,w.vdst⟩
  have a := k_close hγ we w' hf.symm hg'.symm hu.symm
  rw [independent sep hd we.wraps,offset,offset,stable hα hγ hg,
    stable hα a (high_low sep hi we.wraps.valid).2.2]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

