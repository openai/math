module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.InterpretationDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.System
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph

/-!
# Interpretation of HCategories

Given the equality of groups from G, system subobjects agree with
mixed Hodge substructures. Then use general theory of systems for
lifting, full faithfulness etc.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred.HCategory

variable {p : Pred qbar HT} (hp : p.HCategory)
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : HSys n} {M : MHS n}

include hp

lemma isSub_iff (hX : p X) (hm : X.HasMHS id M) (S : Submodule ℂ (n → ℂ)) :
    X.IsSub S ↔ M.IsSub S := by
  rw [isSub_iff_group, MHS.isSub_iff_mt, (hp.comparison hX).group_eq, hm.mt_eq]

theorem interpretation : p.HInterpretation where
  toHCategory := hp
  sub _ _ _ _ _ := hp.isSub_iff
  unique _ _ _ X hX := by
    obtain ⟨M, hm⟩ := (hp.comparison hX).mhs
    exact ⟨M, hm, fun _ hm' => hm'.unique hm⟩
  matches_mhs _ _ _ X _ hX hm :=
    ⟨hm.W_eq, hm.F_eq, (hp.comparison hX).group_eq.trans hm.mt_eq⟩
  purity _ _ _ _ _ hX hm w := by
    rw [← hm.W_eq]
    exact ⟨fun hw => ⟨hw.W_eq_bot (by omega), hw.W_eq_top_of_exhaustive
      hm.isMHS.exhausts⟩, fun h => pureWeight_of_W h.1 h.2⟩
  hom _ _ _ _ _ hX hm _ _ _ _ _ hY hn f := by
    rw [← isSub_matGraph_iff, hp.isSub_iff (hp.sum hX hY) (hm.sum hn),
      ← MHS.sys_isSub, MHS.sum_sys, isSub_matGraph_iff, MHS.sys_isHom]
  lift_mono _ _ _ _ _ hX hm _ _ _ _ _ hf hi := by
    have hf' := MHS.sys_isHom.mpr hf
    have hs := (hp.isSub_iff hX hm _).mpr (MHS.sys_isSub.mp hf'.range)
    obtain ⟨Y, hg⟩ := hs.exists_domain hf'.rat hi
    exact ⟨Y, hp.toTensorClosed.mono hX hg hi, hm.of_mono hg hf hi, hg⟩
  lift_epi _ _ _ _ _ hX hm _ _ _ _ _ hf hi := by
    have hf' := MHS.sys_isHom.mpr hf
    have hs := (hp.isSub_iff hX hm _).mpr (MHS.sys_isSub.mp hf'.ker)
    obtain ⟨Y, hg⟩ := hs.exists_codomain hf'.rat hi
    exact ⟨Y, hp.toTensorClosed.epi hX hg hi, hm.of_epi hg hf hi, hg⟩

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred.HCategory
