module

public import OAI.NumberTheory.Langlands.LiftBi
public import OAI.NumberTheory.Langlands.Law.Basic
import OAI.NumberTheory.Langlands.Law.ObservePost
import OAI.CategoryTheory.Langlands.BoxAc.LawBox
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AI.AIRank

/-!
Equality (or scaling) of laws extends from rank-generators when
the bifunctors are scaling in that variable.
-/

public section

namespace OAI.NumberTheory.Langlands

open Law CategoryTheory.Langlands.BoxAc

variable [RankGenerationAPI] {C D A E E' : Ac.{0}}
  [Abel D] [Measured D] [Abel E] [Measured E] [Abel E'] [Measured E']
  {i : AF C D} {r : ℝ}

/-- Joint model for proportional laws. -/
theorem Law.joint_model [LengthComplete E] [LengthComplete E']
    (F : BiAF C A E) (G : BiAF C A E') (hr : 0 ≤ r)
    (h : ∀ t, observeBi G t = r * observeBi F t) :
    ∃ (U : Ac.{0}) (_ : Abel U) (_ : Measured U) (_ : LengthComplete U)
        (P : BiAF C A U) (j : AF U E) (k : AF U E'),
      j.Scales 1 ∧ k.Scales r ∧ Nonempty (BiAI (P.post j) F) ∧ Nonempty (BiAI (P.post k) G) := by
  obtain ⟨U, _, _, _, i, j, hi, hj, ⟨e⟩⟩ := RankGenerationAPI.factor (lift F)
  let P := (box C A).post i
  let d : BiAI (P.post j) F := (box C A).postAI e
  have link ⦃X Y⦄ (f : Mor X Y) :
      (len E').rk ((lift G).map f) = r * (len U).rk (i.map f) := by
    rw [← hj.rk_eq, ← i.seq_map, e.rk_eq]
    exact (observe_rel_iff (lift G) (lift F) (fun a b => a = r*b)).mp h f
  obtain ⟨k, hk, ⟨e'⟩⟩ := hi.lift (lift G) hr link
  exact ⟨U, _, _, inferInstance, P, j, k, hj, hk, ⟨d⟩, ⟨(box C A).postAI e'⟩⟩

namespace AF.RankGenerates

variable {F : BiAF D A E} {G : BiAF D A E'}

private theorem observe_smul_complete [LengthComplete E] [LengthComplete E']
    (hi : i.RankGenerates) (hF : F.RightScaling) (hG : G.RightScaling) (hr : 0 ≤ r)
    (h : ∀ t, (observeBi G).pull i t = r * (observeBi F).pull i t) :
    ∀ t, observeBi G t = r * observeBi F t := by
  obtain ⟨U, _, _, _, P, j, k, hj, hk, ⟨e⟩, ⟨e'⟩⟩ :=
    joint_model (F.pre i (id A)) (G.pre i (id A)) hr h
  obtain ⟨H, hH, d, a, -⟩ := hi.descend_bi hj hF e
  obtain ⟨b, -⟩ := hi.lift_bi_iso (hH.post hk) hG ((d.post k).trans e')
  intro t
  rw [← observeBi_iso a, ← observeBi_iso b, observeBi_post _ hj, observeBi_post _ hk, one_mul]

theorem observe_smul (hi : i.RankGenerates) (hF : F.RightScaling)
    (hG : G.RightScaling) (hr : 0 ≤ r)
    (h : ∀ t, (observeBi G).pull i t = r * (observeBi F).pull i t) :
    ∀ t, observeBi G t = r * observeBi F t := by
  obtain ⟨U, _, _, _, j, -, hj⟩ := RankGenerationAPI.completion E
  obtain ⟨V, _, _, _, k, -, hk⟩ := RankGenerationAPI.completion E'
  rw [← observeBi_post_one hj, ← observeBi_post_one hk] at h ⊢
  exact observe_smul_complete hi (hF.post hj) (hG.post hk) hr h

theorem observe_eq (hi : i.RankGenerates) (hF : F.RightScaling)
    (hG : G.RightScaling)
    (h : (observeBi F).pull i = (observeBi G).pull i) :
    observeBi F = observeBi G := by
  funext t
  rw [hi.observe_smul hG hF zero_le_one (fun _ => by rw [one_mul, h]) t, one_mul]

end AF.RankGenerates
end OAI.NumberTheory.Langlands
