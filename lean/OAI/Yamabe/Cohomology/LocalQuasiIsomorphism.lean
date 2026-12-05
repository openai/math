module

public import OAI.Yamabe.Cohomology.MappingCone
public import OAI.Yamabe.Cohomology.FlabbyDescent

namespace OAI

/-! Local quasi-isomorphism criterion. -/

set_option autoImplicit false
public section
namespace Yamabe.Cohomology.AlexanderSpanier.Presheaf.Map
open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {F : Presheaf X} {G : Presheaf X} (f : F.Map G)

theorem iso_of_basis (hf : F.Flabby) (hg : G.Flabby) (sf : F.BoundedBelow) (sg : G.BoundedBelow)
    (hl : ∀ x (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ (f V).QuasiIso) :
    f.QuasiIso := by
  have h : ∀ i, f.cone.Vanishes i := by
    apply acyclic_of_basis (f.cone_flabby hf hg) (f.cone_safe sf sg)
    intro x U hx
    obtain ⟨V,hv,e,hi⟩ := hl x U hx
    exact ⟨V,hv,e,(f V).iso_iff_cone.mp hi⟩
  exact fun U => (f U).iso_iff_cone.mpr (fun i => h i U)

theorem iso_of_loc (hf : F.Flabby) (hg : G.Flabby) (sf : F.BoundedBelow) (sg : G.BoundedBelow)
    (hi : ∀ n U a, (F U).ClassHasDegree n a → (f U).onCohomology a = 0 → ∀ x ∈ U,
      ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, (F.res e).onCohomology a = 0)
    (hs : ∀ n U b, (G U).ClassHasDegree n b → ∀ x ∈ U,
      ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, ∃ a, (f V).onCohomology a = (G.res e).onCohomology b) :
    f.QuasiIso := by
  have h : ∀ i, f.cone.Vanishes i := by
    intro i
    apply z_of_loc (f.cone_flabby hf hg) (f.cone_safe sf sg)
    intro n _ U c hc x hx
    obtain ⟨V,hv,e,hz⟩ := hi _ U _ ((f U).fst.maps_classHasDegree hc) ((f U).h_fst c) x hx
    rw [f.res_fst] at hz
    obtain ⟨b,hb,eq⟩ := ((f V).atCone_classHasDegree ((f.cone.res e).maps_classHasDegree hc)).mp hz
    obtain ⟨W,hw,d,hd⟩ := hs _ _ b hb x hv
    refine ⟨W,hw,d.trans e,?_⟩
    rw [← f.cone.trans_h e d,← eq,f.res_send]
    exact ((f W).atY _).mpr hd
  exact fun U => (f U).iso_iff_cone.mpr (fun i => h i U)

end Yamabe.Cohomology.AlexanderSpanier.Presheaf.Map

end

end OAI
