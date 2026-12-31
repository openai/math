module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Proceeds

/-!
# Spring: local secant recovery target
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Arc
open Voice Rule Filter Topology
variable {l u w : ℝ}

variable (D) in
/-- Amplified template at X. Its mass has loss along F at most w
on all small positive secants. Close to target T when T also lies in
the rank interval. -/
structure Spring (X : M.Sq m.A.pos) (F : M.Rect m.A.pos J.pos)
    (T : Rule m E) (l u w : ℝ) where
  G : N
  pos : 0 < len N G
  Z : Rule m (E ⊗ₒ G)
  good : D.Formula Z
  upper : D.mass Z X ≤ u * len N G
  overlap : l * len N G ≤ D.mass (Z ⊓ T.amplify ⊤) X
  ray : ∀ᶠ z in 𝓝[>] 0, D.mass Z X - D.mass Z (ModeShift X F z) ≤ z * w * len N G

lemma Legal.mode (hx : D.Legal m X) {ι : Type} [Fintype ι] (F : M.Rect m.A.pos ι)
    {z} (hz : 0 ≤ z) : D.Legal m (ModeShift X F z) :=
  hx.mono (by rw [ModeShift,add_sub_cancel_left]; exact (M.psd_gram _).smul hz)

variable [SurfaceTheorem]

theorem spring_min (hx : D.Legal m X) (ht : D.Formula T)
    {Z : Rule m (E ⊗ₒ G)} (hz : D.Formula Z) (gp : 0 < len N G)
    (upper : D.mass Z X ≤ u * len N G)
    {r} (hr : 0 ≤ r)
    (overlap : l * len N G ≤ D.mass (Z ⊓ T.amplify ⊤) (ModeShift X F r))
    (profit : D.mass Z X - D.mass Z (ModeShift X F r) < r * w * len N G) :
    ∃ z ∈ Set.Icc 0 r, Nonempty (D.Spring (ModeShift X F z) F T l u w) := by
  let f := fun z => D.mass Z (ModeShift X F z) + z*w*len N G
  have c : ContinuousOn f (Set.Icc 0 r) :=
    ((D.surface.lip hz).continuousOn.comp
      (by unfold ModeShift; fun_prop) (fun _ hz => hx.mode F hz.1)).add (by fun_prop)
  obtain ⟨z,hz',mn⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hr) c
  have hy := hx.mode F hz'.1
  refine ⟨z,hz',⟨G,gp,Z,hz,(D.surface.anti hz hx hy ?_).trans upper,
    overlap.trans (D.surface.anti (Template.inf hz (ht.amplify _)) hy (hx.mode F hr) ?_),?_⟩⟩
  · rw [ModeShift,add_sub_cancel_left]; exact (M.psd_gram _).smul hz'.1
  · rw [ModeShift,ModeShift,add_sub_add_left_eq_sub,← sub_smul]
    exact (M.psd_gram _).smul (sub_nonneg.mpr hz'.2)
  have h : z < r := by
    refine lt_of_le_of_ne hz'.2 ?_
    rintro rfl
    have e := mn (Set.left_mem_Icc.mpr hr)
    simp [f, ModeShift] at e
    unfold ModeShift at profit; linarith only [e,profit]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr h))] with t (ht : 0 < t) (k : t < r-z)
  have e : f z ≤ f (z+t) := mn (show z+t ∈ Set.Icc 0 r from ⟨add_nonneg hz'.1 ht.le,by linarith⟩)
  simp only [f, ModeShift, add_smul, ← add_assoc] at e
  unfold ModeShift
  linarith only [e]

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
