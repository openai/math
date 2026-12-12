module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffScheme
public import OAI.NumberTheory.Transcendence.Eff.RealDefs

/-! # Inputs for a complex base point

`EBASE R s` binds a point of Spec R, given to the algorithm by the
function interpreting ring elements as complex algebraic numbers
(as `exactC`).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry

variable {R : Type} [CommRing R] [ERep R]

noncomputable def baseExact (s : (Sp R).pt ℂ) : ETask :=
  INPUT r : R, exactC (s.toRingHom r)

/-- Complex base point, given via exact complex algebraic numbers. -/
scoped macro "EBASE " R:term:max ss:(ppSpace ident)+ ", " t:term : term =>
  do ss.foldrM (init := t) fun s t =>
    `(ALL $s:ident : (Sp $R).pt ℂ, baseExact $s ⟶ₑ $t)

/-- A family of complex base points. -/
noncomputable def baseFamily {T : Type} [SACode T] (s : T → (Sp R).pt ℂ) : ETask :=
  INPUT r : R, esa (fun t => (s t).toRingHom r)

end OAI.NumberTheory.Transcendence.Effective
