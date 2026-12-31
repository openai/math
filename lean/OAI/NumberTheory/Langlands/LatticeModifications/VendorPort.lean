module

public import OAI.NumberTheory.Langlands.Fidelity
public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed


/-!
# A lens realizing a wind

`VendorKit` is the existence interface. A valid junction between the active
systems lifts to an exact length-preserving functor into the step. When
the junction respects support-freeness, this comes with a system of
placements compatible with tensor (a lens). Also, fractions can be issued
in any family of banks to which support is transferred.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter
namespace Costume.Spine.Wind

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)

structure Tunnel [Serre.Available.{0}] where
  lens : Lens (x.eye v) U (fun i => (y i).eye (w i))
  one : lens.r = 1
  closed : lens.Closed
  core : lens.From s.inc h.along
  src : lens.From x.wire (fun i => (y i).wire)
  square (X) : lens.Pas (core.cross (s.core X)) (src.cross X)
    (s.through.app X).hom (fun i => ((h.align i).app X).hom)
  rel_iff (X p q) :
    h.blow.rel ((s.port v).tag p) (fun i => (h.sees i).tag (q i)) ↔
      (lens.clasp (core.cross X)).Tints p q
  tracks_iff (X p q) :
    h.Tracks X p q ↔ (lens.clasp (src.cross X)).Tints p q
  issues₂ {r d} :
    h.Guards U r d → (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → lens.Issues₂ r d

end Costume.Spine.Wind


class VendorKit : Prop where
  tunnel [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} {s : x.Spine} {v : x.View}
    {I : Type} {T : Theme I} {y : Costume.Yearly E T}
    {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
    (h : s.Wind v t w) (U : UFrame I) :
    h.Valid U → h.Fidelity U → Nonempty (h.Tunnel U)

end OAI.NumberTheory.Langlands.LatticeModifications
