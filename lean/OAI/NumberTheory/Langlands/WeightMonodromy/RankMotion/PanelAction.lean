module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Mobile
public import OAI.NumberTheory.Langlands.Panel
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Panel.PanelBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Ambient action of a panel and route of patchwise gates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Combinatorics.Langlands

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable {Ω I G : Type}

def panelAction (P : Panel Ω C D) (X : C) (σ : G → Equiv.Perm Ω) :
    Action (Sb X) G (P.J X) where
  amp := {
    toFun := P.J.sub
    map_sup' := by exact P.exactJ.sub_sup
    map_inf' := by exact P.exactJ.sub_inf
    map_top' := by simp
    map_bot' := by simp
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' := by
      have hs : P.J.Scales 1 := AF.scales_one_iff.mpr ⟨P.exactJ,P.len_J⟩
      exact hs.sb_mul }
  shift g := (P.gate (σ g)).app X
  stable g := by exact (P.gate (σ g)).push_sub

lemma panel_cover {X : C} {v : I → Sb X} {S : Finset I}
    (P : Panel Ω C D) (cov : S.sup v = ⊤) :
    S.sup (fun i => P.J.sub (v i)) = ⊤ := by
  let F := (panelAction P X (fun _ : Unit => 1)).amp
  change S.sup (F.toBoundedLatticeHom ∘ v) = _
  rw [← map_finset_sup,cov,map_top]

lemma Route.gates [Add G]
    {X : C} {v : I → Sb X} {S : Finset I}
    {P : Panel Ω C D} {σ : G → Equiv.Perm Ω}
    (τ : I → G → Equiv.Perm Ω)
    (cov : S.sup v = ⊤)
    (eq : ∀ h, ∀ i ∈ S, ∀ g, τ i g * σ h = σ h * τ i (g + h))
    {e : (I → G) → IsoA (P.J X) (P.J X)}
    (patch : ∀ s, ∀ i ∈ S, ∀ x ∈ P.J.sub (v i),
      (e s).hom x = ((P.gate (τ i (s i))).app X).hom x) :
    Route (panelAction P X σ) v e := by
  refine ⟨S, fun i g => ((P.gate (τ i g)).app X).hom, panel_cover P cov,
    fun i _ g x => ((P.gate (τ i g)).push_sub x).le,
    fun h i hi g => ?_, patch⟩
  exact (P.laws.gate_mul ..).symm.trans (by rw [eq h i hi, P.laws.gate_mul]; rfl)


private lemma patch_sup (P : Panel Ω C D) (X : C) (z t)
    (a b : Sb X) :
    P.slice X z t ⊓ P.J.sub (a ⊔ b) =
      P.slice X z t ⊓ P.J.sub a ⊔ P.slice X z t ⊓ P.J.sub b := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  have proj (u : Sb X) : P.slice X (p.point x) t ⊓ P.J.sub u =
      ((P.proj p x t).app X).push (P.J.sub u) := by
    rw [AF.sub, ← P.push_slice, P.slice_point, ← Mor.range_seq, ← Mor.range_seq,
      (P.proj ..).natural]
  rw [proj, proj, proj, P.exactJ.sub_sup, Mor.push_sup]

variable [Fintype I] [Add G]

lemma Readable.patches
    (P : Panel Ω C D) (X : C)
    {σ : G → Equiv.Perm Ω} {v : I → Sb X} {η : ℝ}
    {f : (I → G) → Sb (P.J X)}
    (S : Finset I) (z : I → G → BookPoint Ω)
    (shift : ∀ h, ∀ i ∈ S, ∀ g, (z i g).comap (σ h) = z i (g + h))
    (t : ℝ)
    (approx : ∀ s, dist (f s) (S.sup (fun i =>
      P.slice X (z i (s i)) t ⊓ P.J.sub (v i))) ≤ |η|) :
    Readable (panelAction P X σ) v η f := by
  classical
  right; right
  refine ⟨fun i g a => if i ∈ S then P.slice X (z i g) t ⊓ P.J.sub a else ⊥,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i g a
    dsimp only
    split
    · exact inf_le_right
    · exact bot_le
  · intro i g a b
    dsimp only
    split
    · exact patch_sup ..
    · rw [sup_idem]
  · intro i g a b
    dsimp only
    split
    · refine (gap_inf₂ ..).trans ?_
      rw [gap_self, zero_add]
      exact ((panelAction P X σ).amp.gap_apply a b).le
    · rw [gap_self, one_mul]
      exact gap_nonneg ..
  · intro h i g a
    dsimp only
    split
    · rename_i hi
      change ((P.gate (σ h)).app X).hom.push _ = _
      rw [(IsoA.hom_monic _).push_inf, P.gate_slice, shift h i hi, AI.push_sub]
    · rw [Mor.push_bot]
  · intro s
    rw [one_mul,
      show Finset.univ.sup _ = S.sup (fun i => P.slice X (z i (s i)) t ⊓ P.J.sub (v i)) from ?_]
    · exact approx s
    · dsimp only
      refine le_antisymm (Finset.sup_le (fun i _ => ?_)) (Finset.sup_le (fun i hi => ?_))
      · split
        · exact Finset.le_sup (f := fun i => P.slice X (z i (s i)) t ⊓ P.J.sub (v i)) (by assumption)
        · exact bot_le
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
        simp only [hi, ite_true, le_refl]

lemma Readable.slice
    (P : Panel Ω C D) (X : C)
    {σ : G → Equiv.Perm Ω} {v : I → Sb X} {η : ℝ}
    (cov : Finset.univ.sup v = ⊤)
    {z : BookPoint Ω} (fix : ∀ h, z.comap (σ h) = z)
    (t : ℝ) :
    Readable (panelAction P X σ) v η (fun _ => P.slice X z t) := by
  let F : SupBotHom (Sb X) (Sb (P.J X)) := {
    toFun := fun a => P.slice X z t ⊓ P.J.sub a
    map_sup' := patch_sup P X z t
    map_bot' := by simp
  }
  refine .patches P X Finset.univ (fun _ _ => z) (fun h _ _ _ => fix h) t (fun _ => ?_)
  change dist (P.slice X z t) (Finset.univ.sup (F ∘ v)) ≤ _
  rw [← map_finset_sup, cov]
  simp [F]

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
