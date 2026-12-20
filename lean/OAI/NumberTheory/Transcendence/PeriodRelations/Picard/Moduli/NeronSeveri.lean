module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.NeronSeveri


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

abbrev Base (k : Type) [Field k] := Over (Sp k)

/-- Reducible constructor. -/
abbrev base {Y : Scheme.{0}} (f : Y ⟶ Sp k) : Base k := ⟨Y, ⟨⟨⟩⟩, f⟩

abbrev star (k : Type) [Field k] : Base k := base (𝟙 (Sp k))

variable (X : SchFT k)

/-- Product of X and a base. -/
abbrev prod (T : Base k) := pullback X.π T.hom
abbrev fst (T : Base k) : prod X T ⟶ X.X := pullback.fst _ _
abbrev snd (T : Base k) : prod X T ⟶ T.left := pullback.snd _ _

variable {T U : Base k}

/-- Change base. -/
def act (f : T ⟶ U) : prod X T ⟶ prod X U :=
  pullback.lift (fst X T) (snd X T ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

/-- k-fiber. -/
def atPt (t : star k ⟶ T) : X.X ⟶ prod X T :=
  pullback.lift (𝟙 _) (X.π ≫ t.left) (by
    rw [Category.assoc, Over.w, Category.id_comp]
    exact (Category.comp_id _).symm)

/-- Picard scheme. Represents line bundles modulo pullback. -/
structure ModuliSpace where
  P : Base k
  universal : (prod X P).Line
  represents {T : Base k} (L : (prod X T).Line) :
    ∃! f : T ⟶ P, ∃ M : T.left.Line,
      L.Isomorphic ((act X f).lineMap universal * (snd X T).lineMap M)
  lft : LocallyOfFiniteType P.hom

/-- Line bundles parametrized by the k-points. -/
def member (S : ModuliSpace X) (t : star k ⟶ S.P) : X.X.Line :=
  (atPt X t).lineMap S.universal

/-- Connected component label. -/
def cc (t : star k ⟶ T) : ConnectedComponents T.left :=
  ConnectedComponents.mk (t.left (default : Sp k))

/-- Picard scheme exists, parametrizes line bundles on X, has
every component inhabited by a k-point, and connected component
agrees with NS class. Also, equivalence on X can be realized
with a smooth projective curve. -/
structure Results : Prop where
  scheme : Nonempty (ModuliSpace X)
  point (S : ModuliSpace X) (L : X.X.Line) : ∃! t, L.Isomorphic (member X S t)
  surjective (S : ModuliSpace X) : Function.Surjective (cc (T := S.P))
  component (S : ModuliSpace X) (t u : star k ⟶ S.P) :
    clNS X (member X S t) = clNS X (member X S u) ↔ cc t = cc u
  curve (L M : X.X.Line) : clNS X L = clNS X M ↔
    ∃ (C : SchFT k) (_ : ConnectedSpace C.X) (_ : IsProjective C.π)
      (_ : Smooth C.π) (_ : topologicalKrullDim C.X = 1)
      (F : (X.prod C).X.Line) (t u : AGp.Duality.star k ⟶ C),
      L.Isomorphic ((slice X t).hom.lineMap F) ∧
      M.Isomorphic ((slice X u).hom.lineMap F)

def Theorem : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k], (Sp k).pt ℂ →
    ∀ (X : SchFT k) [ConnectedSpace X.X] [Smooth X.π] [IsProjective X.π],
      Results X

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
