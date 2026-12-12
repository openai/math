module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.ProbeSite

/-!
# Cohomology of a probe complex

A natural additive retraction of restriction to the probes identifies each
degree of the complex with the corresponding sheaf sections. The same
retraction splits the Godement coaugmentation, so the comparison with
derived sections is a quasi-isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.ProbeComplex

open CategoryTheory Betti

variable {B : Type} [TopologicalSpace B]
  {U V : SpaceOver B} (N : ProbeComplex B)

structure SectionDecomposition (i : ℤ) where
  assemble (T : SpaceOver B) : N.ProbeValues T i →+ (N.complex T).E i
  assemble_restrictToProbes (T : SpaceOver B) (x) : assemble T (N.restrictToProbes T i x) = x
  restrict_assemble {S T : SpaceOver B} (f : S ⟶ T) (x) :
    (N.restrict f).f i (assemble T x) = assemble S (fun p g => x p (g ≫ f))

def toSections (U : SpaceOver B) :
    N.complex U ⟶ₖ N.sheaf.sectionCx ((probeSite B).yon U) where
  f i := {
    toFun x := (N.sheets i).mkSec _ (N.restrictToProbes_comm U i x)
    map_zero' := Sheets.Hom.ext (map_zero (N.restrictToProbes U i))
    map_add' x y := Sheets.Hom.ext (map_add (N.restrictToProbes U i) x y) }
  comm h x := Sheets.Hom.ext (funext fun _ => funext fun f => (N.restrict f).comm h x)

def toDerivedSections (U : SpaceOver B) :
    N.complex U ⟶ₖ N.sheaf.cochains ((probeSite B).yon U) :=
  (N.sheaf.intoCochains _).comp (N.toSections U)

lemma toSections_comp_restrict (f : U ⟶ V) :
    (N.toSections U).comp (N.restrict f) =
      (N.sheaf.res ((probeSite B).yonMap f)).comp (N.toSections V) :=
  Cx.Hom.ext fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun g =>
    Cx.Hom.congr_f (N.restrict_comp g f).symm _)

lemma toDerivedSections_comp_restrict (f : U ⟶ V) :
    (N.toDerivedSections U).comp (N.restrict f) =
      (N.sheaf.god.res ((probeSite B).yonMap f)).comp (N.toDerivedSections V) := by
  unfold toDerivedSections
  rw [Cx.Hom.comp_assoc, toSections_comp_restrict]
  rfl

def evaluateGodement (p : PointedProbe B) (i : ℤ) :
    (N.sheaf.term i).sky.stalk p →+ N.ProbeValues p.space i :=
  AddMonoidHom.pi fun q => AddMonoidHom.pi fun f =>
    ((CxSh.extract N.sheaf.stalk q).f i).comp
      ((probeGenerator q p f).actAdd (N.sheaf.term i).sky.sheets)

namespace SectionDecomposition

variable {N} {i : ℤ} (C : N.SectionDecomposition i)
include C

lemma bijective (T : SpaceOver B) : Function.Bijective ((N.toSections T).f i) := by
  change Function.Bijective (fun x => (N.sheets i).mkSec _ (N.restrictToProbes_comm T i x))
  constructor
  · intro x y e
    exact (Function.LeftInverse.injective (C.assemble_restrictToProbes T)) (congrArg Sheets.Hom.app e)
  · intro s
    refine ⟨C.assemble T s.app, Sheets.Hom.ext (funext fun p => funext fun f => ?_)⟩
    change (N.restrict f).f i (C.assemble T s.app) = s p f
    rw [C.restrict_assemble, ← C.assemble_restrictToProbes p.space (s p f)]
    congr 1
    exact (funext fun q => funext fun g => s.good q p g f).symm

lemma split : (N.sheaf.term i).SkySplit := by
  let A := N.sheaf.term i
  have hm : A.sky.sheets.Map A.sheets (fun p x => C.assemble p.space (N.evaluateGodement p i x)) := by
    apply isSheafMap_of_generators
    intro p q f x
    change ((probeGenerator p q f).actCx N.sheaf).f i (C.assemble q.space (N.evaluateGodement q i x)) = _
    rw [actCx_eq_restrict, C.restrict_assemble]
    apply congrArg
    funext r g
    exact congrArg _ ((probeGenerator r p g).comp_act (probeGenerator p q f) A.sky.sheets x)
  refine ⟨⟨fun p => (C.assemble p.space).comp (N.evaluateGodement p i), hm⟩, ?_⟩
  ext p x
  have e : N.evaluateGodement p i (A.coact.app p x) = N.restrictToProbes p.space i x := by
    funext q f
    change ((CxSh.extract N.sheaf.stalk q).f i)
      ((probeGenerator q p f).act A.sky.sheets (A.coact.app p x)) = (N.restrict f).f i x
    rw [(probeGenerator q p f).act_map A.coact.map, ← N.actCx_eq_restrict q p]
    exact A.sheets.extract_coact q _
  exact (congrArg (C.assemble p.space) e).trans (C.assemble_restrictToProbes p.space x)

end SectionDecomposition

theorem toDerivedSections_qiso (b : N.sheaf.BoundedBelow) (c : ∀ i, N.SectionDecomposition i)
    (T : SpaceOver B) : (N.toDerivedSections T).Qiso :=
  (N.sheaf.intoCochains_qiso b _ (fun i => (c i).split.exactOn _)).comp
    (Cx.Hom.qiso_of_bijective _ (fun i => (c i).bijective T))

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.ProbeComplex
