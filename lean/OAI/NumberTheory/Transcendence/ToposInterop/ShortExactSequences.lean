module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
public import OAI.NumberTheory.Transcendence.ToposInterop.Complexes
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-! Short exact sequence compatibility. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory ToposInterop

universe u v
variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J)

namespace AbSh

lemma shortExact_iff (K : ShortComplex (AbSh S)) :
    K.ShortExact ↔ ShortExact K.f K.g := by
  rw [(jointIso_stalkFunctor S).shortExact_iff]
  constructor
  · exact fun h => {
      inj := fun p => (AddCommGrpCat.mono_iff_injective _).mp (h p).mono_f
      exact := fun p => (ShortComplex.ab_exact_iff_function_exact _).mp (h p).exact
      surj := fun p => (AddCommGrpCat.epi_iff_surjective _).mp (h p).epi_g }
  · exact fun h p => {
      exact := (ShortComplex.ab_exact_iff_function_exact _).mpr (h.exact p)
      mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (h.inj p)
      epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (h.surj p) }

lemma map_shortExact_iff (K : ShortComplex (AbSh S)) :
    (K.map (S.abFunctor h)).ShortExact ↔ ShortExact K.f K.g :=
  (CategoryTheory.ShortExact.shortExact_map_iff _).trans (shortExact_iff K)

namespace ShortExact

variable {A B C : AbSh.{u,v} S} {f : A.Hom B} {g : B.Hom C}
variable (s : ShortExact f g)

abbrev diagram (s : ShortExact f g) : ShortComplex (AbSh S) :=
  ShortComplex.mk f g s.comp_eq_zero

abbrev model (s : ShortExact f g) : ShortComplex (Sheaf J AddCommGrpCat) :=
  s.diagram.map (S.abFunctor h)

lemma diagram_exact : s.diagram.ShortExact :=
  (shortExact_iff _).mpr s

lemma model_exact : (s.model h).ShortExact :=
  (map_shortExact_iff h _).mpr s

end ShortExact
end AbSh

namespace CxSh
variable {A B C : CxSh.{u,v} S}

lemma shortExact_terms_iff (f : A.Hom B) (g : B.Hom C) :
    (∀ i, AbSh.ShortExact (f.term i) (g.term i)) ↔ ShortExact f g :=
  ⟨fun h p => ⟨fun i => (h i).inj p, fun i => (h i).exact p, fun i => (h i).surj p⟩,
    fun h i => ⟨fun p => (h p).inj i, fun p => (h p).exact i, fun p => (h p).surj i⟩⟩

lemma complex_shortExact_iff (K : ShortComplex (CxSh S)) :
    (K.map (toComplex S)).ShortExact ↔ ShortExact K.f K.g :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).trans
    ((forall_congr' fun _ => AbSh.shortExact_iff _).trans (shortExact_terms_iff K.f K.g))

lemma model_shortExact_iff (K : ShortComplex (CxSh S)) :
    (K.map (toModel h)).ShortExact ↔ ShortExact K.f K.g := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact, ← shortExact_terms_iff]
  exact forall_congr' fun i => AbSh.map_shortExact_iff h
    ((K.map (toComplex S)).map (HomologicalComplex.eval _ _ i))

namespace ShortExact
variable {f : A.Hom B} {g : B.Hom C}

abbrev diagram (s : ShortExact f g) : ShortComplex (CxSh S) :=
  ShortComplex.mk f g (Hom.ext fun p => (s p).comp_eq_zero)

abbrev model (s : ShortExact f g) :=
  s.diagram.map (toModel h)

lemma model_exact (s : ShortExact f g) : (s.model h).ShortExact :=
  (model_shortExact_iff h _).mpr s

end ShortExact
end CxSh
end OAI.NumberTheory.Transcendence
