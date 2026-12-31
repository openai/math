module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LinearTolerance
public import OAI.NumberTheory.Langlands.AG.VDivBare

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Model

@[expose] public section

/-- Model over a valid layer, projective, modifying at zero only.
Spaces in the class of perfect charted spaces as throughout.
No linearization of the ample line required. -/
structure Cylinder (M : Model O T) : Prop where
  layer : O.Valid
  charted : Charted M.space
  ample : ∃ L, RelAmple M.map L
  closed : UniversallyClosed M.map
  iso : IsoAbove M.map O.generic
  dense : Dense M.generic

/-- Thus, for a normal cylinder, one can use the **very same model**
in `Ordnance.Rig`:
* include the given Reading and assume floor level;
* the `nice` field is automatic;
* the `loose` field is automatic for sufficiently deep Precision,
meaning: each entry exact or exponent at least d.

Moreover vertical divisor groups are the full ordinary ones, via
`bare` (forget linearization). -/
def Admission : Prop :=
  ∀ {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} (M : Model O T),
    M.Cylinder →
    M.Valid ∧
    (∃ d : ℕ, ∀ ⦃N : Precision S⦄, Crewed.Deep N d → M.Loose N) ∧
    (NormalP M.space →
      M.Nice ∧
      Function.Bijective (VDiv.bare (t := M.farm.param)) ∧
      Function.Bijective (VDivR.bare (t := M.farm.param)))

/-- Literal level raising. Take any reading layer at *positive*
frame level. One can literally raise it (pullback along atlas
truncation), with its Reading. Pullback works also on models,
including action compatibility. -/
def LiteralOn (R : Roster) : Prop :=
  ∀ {S : Shape R} {D : Setting R} {O : Layer S}
    (r : Reading D O) (_ : O.Valid) (_ : 0 < O.level) (l : ℕ) (_ : O.level ≤ l),
    ∃ (P : Layer S) (s : Reading D P) (f : P.Map O),
      P.level = l ∧ P.Valid ∧ f.e = 1 ∧ f.Reads s r ∧
      IsPullback f.map P.base O.base (S.forget f.le) ∧
      ∀ {T} (M : Model O T), M.Cylinder →
        ∃ (L : Model P T) (a : L.Map M),
          a.layer = f ∧ IsPullback a.map L.map M.map f.map ∧
          L.act.Equivariant M.act a.map ∧
          L.Cylinder ∧
          (NormalP M.space → NormalP L.space) ∧
          (∀ {N}, M.Loose N → L.Loose N)

def Literal : Prop := ∀ {R}, LiteralOn R

/-- Maps between models, equivariance automatic. -/
def AutoMap : Prop :=
  ∀ {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S}
    (f : P.Map O) (_ : f.e = 1)
    {M : Model O T} {L : Model P T} (_ : M.Valid) (_ : L.Valid)
    (g : L.space ⟶ M.space) (_ : g ≫ M.map = L.map ≫ f.map),
    ∃ a : L.Map M, a.layer = f ∧ a.map = g ∧ L.act.Equivariant M.act a.map

end

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

