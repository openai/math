module

public import OAI.NumberTheory.Langlands.Transverse.Augment
public import OAI.NumberTheory.Langlands.Transverse.Amplify
import OAI.NumberTheory.Langlands.Transverse.PairAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Projective maps normalized on a second summand
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

variable {X Y W Z : C}

theorem Projects.preSplit {f : Mor (X ⊗ₒ W) Y} {x ε : ℝ}
    (hf : Projects r f x ε) {i : Mor Z X} {j : Mor X Z} (e : i ≫ₐ j = aid _) :
    Projects r (i ▷ₐ W ≫ₐ f) x ε := by
  rw [projects_iff_image]
  intro Q T L h p η hp
  simpa only [h.split_len e, T.cyl_map, Q.map_seq] using hf.image h (hp.split h e)

variable [Abel C] [Measured C] [TensorMeasured C]

theorem Projects.isIso {f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)}
    (hf : Projects (len C) f (len C Y) 0) (hw : len C W = 1)
    (eq : len C Y = len C X) :
    f.IsIso := by
  let S := WireSys.ofCategory C
  have hr := hf.transverse hw (S := S) (funext (WireSys.mass_ofCategory C))
    (p := ⊤) (fun _ _ => S.rk_rect ..)
  rw [S.ten.cyl_top] at hr
  change S.len.rank f = min (S.mass X) _ at hr
  rw [show S.mass X = _ from WireSys.mass_ofCategory C X, eq, min_self] at hr
  rw [(len_faithful C).isIso_iff, ← Length.toPP_rank, len_tObj, len_tObj, hw,
    mul_one, mul_one, eq]
  exact ⟨hr,hr⟩

theorem Strong.graphProj (h : Strong (len C)) (X Y : C) :
    ∀ᶠ W in batteryFilter (len C), ∃ f : Mor (bip X Y ⊗ₒ W) (Y ⊗ₒ W),
      Projects (len C) f (len C Y) 0 ∧ bip.inr ▷ₐ W ≫ₐ f = aid _ := by
  apply ((h.eventually_projects (bip X Y) Y).and (batteryFilter.mass _)).mono
  rintro W ⟨⟨f,hf⟩,hw⟩
  have iso : (bip.inr ▷ₐ W ≫ₐ f).IsIso := (hf.preSplit (bip.inr_snd X Y)).isIso hw rfl
  refine ⟨_, hf.post iso.iso.symm, ?_⟩
  rw [← Mor.seq_assoc]
  exact iso.iso.hom_inv

end OAI.NumberTheory.Langlands.Transverse
