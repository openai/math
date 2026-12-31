module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Ignite.IgniteAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Stitch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Quarry
import OAI.NumberTheory.Langlands.UFrame.StrongExist

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Boot

open Analysis.Langlands
open Fwd Fwd.E Pitch _root_.Filter
variable [PeriodRings]

private theorem plant {P : Seed} {R : P.Registry} {Q : Geo → Prop} (sup : Supply R Q) :
    ∃ (I : Type) (U : UFrame I) (f : Farm P U),
      U.Strong ℝ ∧ f.Fit ∧ (∀ i, Q (f.geo i)) ∧
      Tendsto (fun i => (f i).m) U.f atTop ∧
      ∃ d e : ℝ, 0 < d ∧ 0 < e ∧ ∀ i, Nonempty (Fuel R d e (f i)) := by
  obtain ⟨I,U,_,hU⟩ := UFrame.omega.exists_reindex_strong ℝ
  obtain ⟨d,e,hd,he,h⟩ := sup
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let := hU.ci
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto U
  choose v vm vq vf using fun i => hn (max n (k i)) (le_max_left ..)
  have ht : Tendsto (fun i => (v i).m) U.f atTop :=
    tendsto_atTop_mono (fun i => (vm i).symm ▸ le_max_right ..) hk
  have hM : Huge (U.cls fun i => (v i).M) := by
    refine huge_iff.mpr fun j => ?_
    change ∀ᶠ i in U.f, (j : ℝ) < ((v i).m : ℝ)
    exact (ht.eventually (eventually_gt_atTop j)).mono fun _ hi => by exact_mod_cast hi
  refine ⟨I,U,⟨v,hM⟩,hU,⟨?_,?_⟩,vq,ht,d,e,hd,he,vf⟩
  · exact Eventually.of_forall fun i => (vf i).some.fit
  · refine ⟨fun i => (v i).M ^ 255, ?_, ?_⟩
    · change Moderate (U.cls fun i => (v i).M) _
      exact moderate_self.pow _
    · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
      refine ⟨one_le_pow₀ ?_, (vf i).some.budget⟩
      change 1 ≤ ((v i).m : ℝ)
      exact_mod_cast hi

theorem ignite [HaveScene] : Ignite where
  boot u hu Q hq P R := by
    have sticker : Sticker := @Pixel.budget_of_meshBudget
    obtain ⟨I,U,f,hU,hf,hQ,ht,d,e,hd,he,H⟩ := plant (quarry sticker u hu Q hq P R)
    refine ⟨I,U,f,hU,hf,?_,hQ⟩
    have normal : Normal := by
      intro S C h A B p t ht'
      rw [h.law_tag, ht', Real.toNNReal_one]
    intro o k x ε hε δ hδ
    obtain ⟨C,hC,h⟩ := stitch normal R hd he o k x hε hδ
    refine ⟨C,hC,?_⟩
    filter_upwards [ht.eventually h] with i hi
    exact hi (f i) rfl (H i).some

end Boot
end OAI.NumberTheory.Langlands.GaloisReciprocity
