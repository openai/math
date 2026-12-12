module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Maps from groups to derived sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh

attribute [local implicit_reducible] Sh.const

variable {S T : Site}
  {G L : Type*} [AddCommGroup G] [AddCommGroup L]
  {U : Sh S} {V : Sh T}

section

variable (A : AbSh S)

/-- Given a map to sections, the induced map of complexes. -/
def fromSectionsOn (m : ℤ) (f : G →+ A.SectionsOn U) :
    Cx.single m G ⟶ₖ (A.single m).cochains U :=
  ((A.single m).intoCochains U).comp
    ((A.singleSections U m).comp (Cx.single.map m f))

def fromSections (m : ℤ) (f : G →+ A.Sections) :
    Cx.single m G ⟶ₖ (A.single m).Rsections :=
  A.fromSectionsOn m f

theorem fromSectionsOn_mk (m : ℤ) (f : G →+ A.SectionsOn U) (x : G) :
    (A.fromSectionsOn m f).f m (Cx.single.mk m x) =
      ((A.single m).intoCochains U).f m ((single.mk m A).onSection U (f x)) := by
  rw [fromSectionsOn, Cx.Hom.comp_f, Cx.Hom.comp_f, singleSections_f]
  rfl

theorem fromSectionsOn_H (m : ℤ) (f : G →+ A.SectionsOn U) (x : G) :
    (A.fromSectionsOn m f).H m ((Cx.single.HEquiv m G).symm x) =
      A.sectionEquivOn U m (f x) := by
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _),
    fromSectionsOn_mk, sectionEquivOn_apply]

open Function

theorem bijective_fromSectionsOn_H_iff (m : ℤ) (f : G →+ A.SectionsOn U) :
    Bijective ((A.fromSectionsOn m f).H m) ↔ Bijective f := by
  rw [← (Cx.single.HEquiv m G).symm.bijective.of_comp_iff,
    show _ ∘ ⇑(Cx.single.HEquiv m G).symm = _ from funext (A.fromSectionsOn_H m f)]
  exact (A.sectionEquivOn U m).bijective.of_comp_iff' _

theorem qiso_fromSectionsOn_iff (f : G →+ A.SectionsOn U) :
    (A.fromSectionsOn 0 f).Qiso ↔ A.AcyclicOn U ∧ Bijective f := by
  have sub {i : ℤ} (hi : i ≠ 0) : Subsingleton ((Cx.single 0 G).H i) := by
    have := Cx.single.subsingleton (A := G) hi
    infer_instance
  rw [← bijective_fromSectionsOn_H_iff A 0]
  constructor
  · exact fun h => ⟨fun i hi => by
      have := sub hi.ne'
      exact (h i).surjective.subsingleton, h 0⟩
  · rintro ⟨h, h0⟩ i
    by_cases hi : i = 0
    · subst i; exact h0
    exact ⟨fun _ _ _ => (sub hi).elim _ _, fun _ => ⟨0, (h.subsingleton hi).elim _ _⟩⟩

theorem fromSections_H (m : ℤ) (f : G →+ A.Sections) (x : G) :
    (A.fromSections m f).H m ((Cx.single.HEquiv m G).symm x) =
      A.sectionEquiv m (f x) := A.fromSectionsOn_H (U := Sh.const S Unit) m f x

theorem qiso_fromSections_iff (f : G →+ A.Sections) :
    (A.fromSections 0 f).Qiso ↔ A.Acyclic ∧ Bijective f :=
  A.qiso_fromSectionsOn_iff (U := Sh.const S Unit) f

theorem fromSectionsOn_comp (m : ℤ) (f : G →+ A.SectionsOn U) (g : L →+ G) :
    A.fromSectionsOn m (f.comp g) = (A.fromSectionsOn m f).comp (Cx.single.map m g) := rfl

theorem fromSections_comp (m : ℤ) (f : G →+ A.Sections) (g : L →+ G) :
    A.fromSections m (f.comp g) = (A.fromSections m f).comp (Cx.single.map m g) := rfl

end

variable {A : AbSh S} {B : AbSh T} {A' : AbSh S}

theorem Arrow.fromSectionsOn (u : A.Arrow B) (k : Sh.Piece u.base U V)
    (m : ℤ) (f : G →+ A.SectionsOn U) :
    ((u.single m).onCochains k).comp (A.fromSectionsOn m f) =
      B.fromSectionsOn m ((u.onSection k).comp f) := by
  unfold AbSh.fromSectionsOn
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoCochains, Cx.Hom.comp_assoc,
    ← Cx.Hom.comp_assoc ((u.single m).onSection k), singleSections]
  rfl

theorem Arrow.fromSections (u : A.Arrow B) (m : ℤ) (f : G →+ A.Sections) :
    (u.single m).rg.comp (A.fromSections m f) =
      B.fromSections m ((u.onSection (.unit _ (Sh.const T Unit))).comp f) :=
  u.fromSectionsOn (.unit _ (Sh.const T Unit)) m f

theorem Hom.fromSectionsOn (u : A.Hom A') (m : ℤ) (f : G →+ A.SectionsOn U) :
    ((u.single m).onCochains U).comp (A.fromSectionsOn m f) =
      A'.fromSectionsOn m ((u.onSection U).comp f) := by
  rw [← CxSh.Hom.onCochains_arrow]
  exact u.arrow.fromSectionsOn (.id U) m f

theorem Hom.fromSections (u : A.Hom A') (m : ℤ) (f : G →+ A.Sections) :
    (u.single m).rg.comp (A.fromSections m f) =
      A'.fromSections m ((u.onSection (Sh.const S Unit)).comp f) :=
  u.fromSectionsOn (U := Sh.const S Unit) m f

section

variable {R K : Type*} [Ring R] [Ring K] {σ : R →+* K}
  [Module R G] [A.Scalar K]

theorem fromSectionsOn_semilinear (m : ℤ) (f : G →+ A.SectionsOn U)
    (h : ∀ r x, f (r • x) = σ r • f x) :
    (A.fromSectionsOn m f).Semilinear σ := by
  intro i r x
  rw [fromSectionsOn, Cx.Hom.comp_f, Cx.Hom.comp_f]
  simp only [AddMonoidHom.comp_apply]
  rw [Cx.single.semilinear_map h, singleSections_linear, CxSh.intoCochains_linear]

end

theorem fromSectionsOn_eq (m : ℤ) (f : G →+ A.SectionsOn U)
    (g : Cx.single m G ⟶ₖ (A.single m).sectionCx U)
    (h : ∀ p y x, ((A.single m).sectionEval _ p y).f m (g.f m (Cx.single.mk m x)) =
      Cx.single.mk m ((f x) p y)) :
    A.fromSectionsOn m f = ((A.single m).intoCochains U).comp g := by
  rw [fromSectionsOn]
  congr 1
  refine Cx.single.desc_ext fun x => ?_
  rw [Cx.Hom.comp_f, singleSections_f]
  exact CxSh.section_ext fun p y => (h p y x).symm

theorem fromSections_eq (m : ℤ) (f : G →+ A.Sections)
    (g : Cx.single m G ⟶ₖ (A.single m).globalCx)
    (h : ∀ p x, ((A.single m).sectionEval _ p ()).f m (g.f m (Cx.single.mk m x)) =
      Cx.single.mk m ((f x) p ())) :
    A.fromSections m f = (A.single m).intoRsections.comp g :=
  fromSectionsOn_eq (U := Sh.const S Unit) m f g (fun p _ => h p)

end OAI.NumberTheory.Transcendence.AbSh
