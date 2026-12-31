module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps

/-! Base change in towers and compatibility with transfers. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Isobar Param

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

structure BCCompat (f : F →+* E) : Prop where
  bc_comp {L : Type} [Field L] [NumberField L] (g : E →+* L) (A : Isobar F) :
    (A.bc f).bc g = A.bc (g.comp f)
  ai_comp {L : Type} [Field L] [NumberField L] (g : E →+* L) (A : Isobar L) :
    (A.ai g).ai f = A.ai (g.comp f)
  transfer {J : Type} {n : J → ℕ} (r : FRep ℂ (Param.PiGL n)) (I : J → Isobar F) :
    r.IsContinuous → (∀ j, (I j).rank = n j) →
    (Isobar.transfer r I).bc f = Isobar.transfer r (fun j ↦ (I j).bc f)


namespace TransferCoeff

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]

private def qlift (F : Type) [Field F] [NumberField F] : ClosureHom ℚ F :=
  ClosureHom.of (algebraMap ℚ F)

variable (K) in
omit [HasCoeff K] in
private lemma lift (f : F →+* E) :
    ∃ a : MotionArc K (qlift F) (qlift E), a.f.base = f := by
  obtain ⟨a,e⟩ := MotionArc.exists_arc K (qlift F) (qlift E) (.of f)
  exact ⟨a,congrArg ClosureHom.base e⟩

lemma injective (h : TransferCoeff K) (ι : ClosureHom ℚ F) :
    Function.Injective (globalParam K ι) := by
  intro A B e
  apply mult_ext; intro p
  rw [← pairing_singleton, ← pairing_singleton, h.pairing ι, h.pairing ι, e]

lemma bc_comp (h : TransferCoeff K) {L : Type} [Field L] [NumberField L]
    (f : F →+* E) (g : E →+* L) (A : Isobar F) :
    (A.bc f).bc g = A.bc (g.comp f) := by
  obtain ⟨a,rfl⟩ := lift K f
  obtain ⟨b,rfl⟩ := lift K g
  apply h.injective (qlift L)
  change _ = globalParam _ _ (A.bc (b.comp a).f.base)
  rw [((h.base b).bc _).eq, ((h.base a).bc _).eq, ((h.base (b.comp a)).bc _).eq,
    comp_comp, MotionArc.comp_map]

theorem bc_id (h : TransferCoeff K) (A : Isobar F) : A.bc (.id F) = A := by
  apply h.injective (qlift F)
  exact ((h.base (.id K (qlift F))).bc A).eq.trans (by rw [MotionArc.id_map,comp_id])

theorem bcCompat (h : TransferCoeff K) (t : Transfer) (f : F →+* E) : BCCompat f where
  bc_comp := h.bc_comp f
  ai_comp g A := by
    apply mult_ext
    intro p
    rw [← pairing_singleton, ← pairing_singleton, ← (t.base f).adj, ← (t.base g).adj,
      h.bc_comp, (t.base _).adj]
  transfer r I hr hI := by
    have hI' : ∀ j, ((I j).bc f).rank = _ := fun j ↦ ((t.base f).bc _ default).rank.trans (hI j)
    obtain ⟨a,rfl⟩ := lift K f
    obtain ⟨V,v,hv⟩ := h.main (qlift F) r I hr hI
    obtain ⟨W,w,hw⟩ := h.main (qlift E) r _ hr hI'
    apply h.injective (qlift E)
    rw [((h.base a).bc _).eq,hv.eq,hw.eq]
    have u : V.Unitary := hv.eq ▸ h.unitary (qlift F) (Isobar.transfer r I)
    apply (v.comp (fun _ ↦ h.unitary _ _) u a.map).unique
    simpa only [((h.base a).bc _).eq] using w

theorem bc_zero (h : TransferCoeff K) (f : F →+* E) : bc f 0 = 0 := by
  obtain ⟨a,rfl⟩ := lift K f
  apply h.injective (qlift E)
  rw [((h.base a).bc _).eq, globalParam_zero, globalParam_zero, comp_zero]

theorem bc_add (h : TransferCoeff K) (f : F →+* E) (A B : Isobar F) :
    (A+B).bc f = A.bc f + B.bc f := by
  obtain ⟨a,rfl⟩ := lift K f
  apply h.injective (qlift E)
  rw [globalParam_add, ((h.base a).bc _).eq, ((h.base a).bc _).eq, ((h.base a).bc _).eq,
    globalParam_add, comp_add]

end TransferCoeff

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
