module

public import OAI.Yamabe.Cohomology.AlexanderSpanier

namespace OAI

open Yamabe.Cohomology.AlexanderSpanier

set_option autoImplicit false

@[expose] public section
namespace Yamabe.Continuation.RationalCohomology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Map inducing an isomorphism on Alexander–Spanier cohomology (in each degree). -/
def CohomologyEquiv (f : X → Y) : Prop :=
    ∃ hf : Continuous f, (cochainComplex.pullbackHom ⟨f,hf⟩).QuasiIso

/-- Alexander–Spanier cohomology of a point. -/
def Acyclic (X : Type*) [TopologicalSpace X] : Prop := CohomologyEquiv (fun _ : X => ())

/-- Vanishing of odd-degree Alexander–Spanier cohomology. -/
def OddVanishes (X : Type*) [TopologicalSpace X] : Prop :=
    ∀ n : ℤ, Odd n → (cochainComplex X).Vanishes n

theorem cohomologyEquiv_iff (f : C(X,Y)) : CohomologyEquiv f ↔
    (cochainComplex.pullbackHom f).QuasiIso :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨f.continuous,h⟩⟩

variable {f : X → Y} {g : Y → Z}

theorem CohomologyEquiv.continuous (h : CohomologyEquiv f) : Continuous f := h.choose

theorem CohomologyEquiv.iso {f : C(X,Y)} (h : CohomologyEquiv f) :
    (cochainComplex.pullbackHom f).QuasiIso := (cohomologyEquiv_iff f).mp h

private theorem cohomologyEquiv_comp_iff (g : C(Y,Z)) (f : C(X,Y)) :
    CohomologyEquiv (g ∘ f) ↔ ((cochainComplex.pullbackHom f).comp (cochainComplex.pullbackHom g)).QuasiIso := by
  have e : cochainComplex.pullbackHom (g.comp f) = (cochainComplex.pullbackHom f).comp (cochainComplex.pullbackHom g) :=
    RationalComplex.Hom.ext _ _ (cochainComplex.pull_comp g f)
  rw [← e, ← cohomologyEquiv_iff]
  exact Iff.rfl

theorem CohomologyEquiv.comp (hg : CohomologyEquiv g) (hf : CohomologyEquiv f) : CohomologyEquiv
    (g ∘ f) := by
  obtain ⟨cfg,hg⟩ := hg
  obtain ⟨cff,hf⟩ := hf
  exact (cohomologyEquiv_comp_iff ⟨g,cfg⟩ ⟨f,cff⟩).mpr (hf.comp hg)

theorem CohomologyEquiv.left (h : CohomologyEquiv (g ∘ f)) (hf : CohomologyEquiv f)
    (hg : Continuous g) : CohomologyEquiv g := by
  obtain ⟨cff,hf⟩ := hf
  exact ⟨hg, ((cohomologyEquiv_comp_iff ⟨g,hg⟩ ⟨f,cff⟩).mp h).right hf⟩

theorem CohomologyEquiv.right (h : CohomologyEquiv (g ∘ f)) (hg : CohomologyEquiv g)
    (hf : Continuous f) : CohomologyEquiv f := by
  obtain ⟨cfg,hg⟩ := hg
  exact ⟨hf, ((cohomologyEquiv_comp_iff ⟨g,cfg⟩ ⟨f,hf⟩).mp h).left hg⟩

theorem CohomologyEquiv.acyclic_iff (h : CohomologyEquiv f) : Acyclic X ↔ Acyclic Y :=
  ⟨fun hx => CohomologyEquiv.left (g := fun _ => ()) hx h continuous_const,
   fun hy => CohomologyEquiv.comp (g := fun _ => ()) hy h⟩

theorem cohomologyEquiv_id : CohomologyEquiv (@id X) := by
  rw [show @id X = (ContinuousMap.id X : X → X) from rfl, cohomologyEquiv_iff]
  have e : cochainComplex.pullbackHom (.id X) = RationalComplex.Hom.id (cochainComplex X) := RationalComplex.Hom.ext _ _ cochainComplex.pull_id
  rw [e]
  exact RationalComplex.Hom.iso_id _

theorem acyclic_unit : Acyclic Unit := by
  rw [Acyclic, show (fun _ : Unit => ()) = id from rfl]
  exact cohomologyEquiv_id

theorem cohomologyEquiv_of_inverse {g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hl : CohomologyEquiv (g ∘ f)) (hr : CohomologyEquiv (f ∘ g)) : CohomologyEquiv f :=
  ⟨hf, fun n =>
    ⟨(((cohomologyEquiv_comp_iff ⟨f,hf⟩ ⟨g,hg⟩).mp hr).inj n).of_comp,
     (((cohomologyEquiv_comp_iff ⟨g,hg⟩ ⟨f,hf⟩).mp hl).surj n).of_comp⟩⟩

theorem cohomologyEquiv_homeomorph (e : X ≃ₜ Y) : CohomologyEquiv e :=
  cohomologyEquiv_of_inverse e.continuous e.symm.continuous
    (by rw [show e.symm ∘ e = id from funext e.symm_apply_apply]; exact cohomologyEquiv_id)
    (by rw [show e ∘ e.symm = id from funext e.apply_symm_apply]; exact cohomologyEquiv_id)

theorem Acyclic.of_homeomorph (e : X ≃ₜ Y) : Acyclic Y → Acyclic X :=
  (cohomologyEquiv_homeomorph e).acyclic_iff.mpr

theorem CohomologyEquiv.z_iff (h : CohomologyEquiv f) (n : ℤ) : (cochainComplex X).Vanishes n ↔
    (cochainComplex Y).Vanishes n := by
  obtain ⟨hf,h⟩ := h
  constructor
  · exact fun hx _ ha => h.inj n _ ha (hx _ ((cochainComplex.pullbackHom ⟨f,hf⟩).maps_classHasDegree ha))
  · intro hy b hb
    obtain ⟨a,ha,rfl⟩ := h.surj n _ hb
    rw [hy _ ha, map_zero]

theorem CohomologyEquiv.even_iff (h : CohomologyEquiv f) :
    OddVanishes X ↔ OddVanishes Y := by simp [OddVanishes, h.z_iff]

end Yamabe.Continuation.RationalCohomology
end

end OAI
