module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIInput
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSNode
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchProjective
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsEstablished
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJAssembleLaws

/-!
# Realization input for CI finiteness
-/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Groups Cell


variable [RealizationKit]

lemma sys_matrices (pp : Deep.PP) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Cell (SchFT K)} {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames (algebraMap K ℂ) m n) (ℓ : Nat.Primes) :
    ∃ b : Module.Basis n ℚ_[ℓ] ((CellGal.bar X).ET ℓ m), ∀ σ,
      LinearMap.toMatrix b b (CellGal.rho X ℓ m σ) = ((r.sys pp K).rhoAdic ℓ σ).val := by
  have hs := (LandsIn.val (K := K)).qbar_of_nf
  obtain ⟨b,hb⟩ := r.b.formsBasis.map_bc (X.isBC_geomEtLift hs ℓ m)
  refine ⟨b, fun σ => ?_⟩
  rw [Frames.sys_rhoAdic]
  refine (Expresses.toMatrix b b _).unique ?_ b.linearIndependent
  erw [hb]
  exact X.expresses_etTrans ℓ hs hs (DFunLike.congr_fun (hs.gal σ .val)) r.b r.b

variable [Geo.Mixed] [HodgePolar]

lemma of_pp (ht : IVHS.LineTheorem.{0}) (pp : Deep.PP) [SysFacts pp]
    (fin : SystemsResults (Geometric pp)) :
    RealizationInput := by
  let a : ArchInput := {
    rule := archRule ⊤
    natural := archRule_natural ⊤
    bounds := by
      intro Y _ _ m n _ _ r
      refine ⟨r.arch_pure ⊤, ?_, ?_⟩
      · change (r.arch ⊤).F id 0 = ⊤
        rw [Frames.arch_F, Frames.F, F_eq_top _ _ _ le_rfl, Submodule.comap_top]
      · change (r.arch ⊤).F id (m+1) = ⊥
        rw [Frames.arch_F, Frames.F, F_eq_bot_of_lt _ _ _ (fun _ => by simp)]
        exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
    polarizes := fun s => HodgePolar.polarizes s
    fil := fun Y m => (single Y).F (.id ℂ) m
    mem := fun r p v => by
      change v ∈ (r.arch ⊤).F id p ↔ _
      rw [Frames.arch_F]
      rfl
    variation := ht }
  exact ⟨fun K _ => ⟨{
    A := a
    sys := sysRule pp K
    natural := sysRule_natural pp (nf_le_qbar K)
    hod := fun _ => rfl
    geometric := fun r => let hg := r.sys_geometric pp (nf_le_qbar K) .val; ⟨hg,hg.etale⟩
    matrices := sys_matrices pp
    integral := fun {X _ _ _ _} r hr ℓ σ i j => by
      change ‖((r.sys pp K).rhoAdic ℓ σ).val i j‖ ≤ 1
      rw [Frames.sys_rhoAdic, ← Cell.proj_etAction _ (.qbar_of_nf .val) .val hr]
      exact (ZHat.proj ℓ ((X.etAction K r.b σ).val i j)).property
    finiteness := fin.finiteness K }⟩⟩

/-- Reuses the simultaneous realization existence node also needed in AJ. -/
theorem RealizationInput.assemblyStep (ht : IVHS.LineTheorem.{0})
    (h : SystemsEstablished) (he : AJ.SysReadyExists) : RealizationInput := by
  obtain ⟨pp, _, _⟩ := he
  exact of_pp ht pp (h _ _ pp.established)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
