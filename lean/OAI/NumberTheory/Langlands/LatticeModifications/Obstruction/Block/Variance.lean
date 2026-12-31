module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Joint

/-!
# Tensor variance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

private lemma shrink {a b : ℝ} (c : ℝ) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * c) :
    a ≤ b := by
  apply le_of_forall_pos_le_add
  intro δ hd
  have d : 0 < 1 + |c| := by positivity
  refine (h _ (div_pos hd d)).trans (add_le_add (le_refl _) ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ d]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) hd.le

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {μ ν V U ε : ℝ} [TensorExact C] [TensorMeasured D]
open Calm

private lemma charged_distance (h : X.Charged d R μ V ε)
    (hp : 0 < ε) (Z : Stage f)
    {F : Score (Sb Z.out)} (hf : F.L2)
    {T : Score (Sb (Z.out ⊗ₒ X.out))} (ht : T.L2) :
    gross (center ((X.pad Z).fees d R) μ) T ≤
      √V * T.nd2 ((post X.out Z.out).mapScore F) + ε * T.nd2 0 := by
  have p := h.calm.probe_up (h.fee_pre Z) (h.padded Z) hp h.sharp
  refine p.distance (hf.mapScore (post X.out Z.out)) ?_ ht
  erw [Score.npair_comm, Score.npair, post_pre_pair, h.calm.aim_mean h.regular]
  simp

/-- Centered fees controlled against a spectator on the passive factor.
Augment by a battery charging near the variance bound; apply the
approximate majorant there. Its mean vanishes and it only sees the
battery and active factors, so pairs to zero against our spectator. -/
lemma Steady.distance (h : X.Steady d R μ V)
    (Z : Stage f) {F : Score (Sb Z.out)} (hf : F.L2)
    {T : Score (Sb (Z.out ⊗ₒ X.out))} (ht : T.L2) :
    gross (center ((X.pad Z).fees d R) μ) T ≤
      √V * T.nd2 ((post X.out Z.out).mapScore F) := by
  apply shrink (T.nd2 0)
  intro ε hp
  obtain ⟨⟨W,w⟩,v,le,k⟩ := h.charge_right hp
  let e := X.assocMid h.good Z W
  let m := e.out.rankHom.comp (post W.out _)
  have p : 0 < m.scale := by
    unfold m
    rw [RankHom.comp_scale, IsoA.scale_rankHom,one_mul]
    exact w
  have u := ((h.pad Z).fee_post W).trans
    (((h.pad Z).right W).fee_wire e (fun _ => rfl))
  apply ((u.center μ).gross_le p ht.l1).trans
  apply (charged_distance k hp Z hf (ht.mapScore m)).trans
  have r : m.mapScore ((post X.out Z.out).mapScore F) =
      (post (X.right W).out Z.out).mapScore F := by
    unfold m
    rw [RankHom.comp_mapScore]
    exact assoc_post F X.out W.out
  erw [← r, m.nd2_mapScore p, m.nd2_mapScore_zero p]
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (T.nd2_nonneg _)) le_rfl

private lemma charged_tensor (h : X.Charged d R μ V ε)
    (hp : 0 < ε) (k : Y.Steady g R ν U)
    {T : Score (Sb (X.out ⊗ₒ Y.out))} (ht : T.L2) :
    earn (center ((X.tensor Y).fees (Sum.elim d g) R) (μ+ν)) 0 T ≤
      (V+U)/2 + ε * T.nd2 0 := by
  -- Approximate majorant for X, then distance bound for Y
  have p := h.calm.probe_up (h.fee_post Y.toStage) (h.right Y.toStage).calm hp h.sharp
  rw [earn,h.tensor_center k.toFair ht.l1]
  refine le_trans ?_ (p.fuse k.nn ht)
  exact sub_le_sub (add_le_add le_rfl
    (k.distance X.toStage (h.regular.center μ).bounded.l2 ht)) le_rfl

/-- Subadditivity of battery variance. -/
theorem Steady.tensor (h : X.Steady d R μ V) (k : Y.Steady g R ν U) :
    (X.tensor Y).Steady (Sum.elim d g) R (μ+ν) (V+U) := by
  apply h.tensor_of_calm k
  intro X h
  refine ⟨h.tensor_mean k, ?_⟩
  intro T ht
  apply shrink (T.nd2 0)
  intro ε hp
  obtain ⟨⟨Z,z⟩,v,le,l⟩ := h.charge hp
  let e := (X.tensorPad Y h.good Z).symm
  let m := e.out.rankHom.comp (pre Z.out _)
  have p : 0 < m.scale := by
    unfold m
    rw [RankHom.comp_scale,IsoA.scale_rankHom,one_mul]
    exact z
  have j := h.toFair.tensor k.toFair
  have u := (j.fee_pre Z).trans ((j.pad Z).fee_wire e (fun _ => rfl))
  apply ((u.center _).earn_le p ht.l1 0).trans
  rw [RankHom.mapScore_zero]
  apply (charged_tensor l hp k (ht.mapScore m)).trans
  erw [m.nd2_mapScore_zero p]
  exact add_le_add (by linarith only [le]) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
