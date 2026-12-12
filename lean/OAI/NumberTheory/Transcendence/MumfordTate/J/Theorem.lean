module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Package
public import OAI.NumberTheory.Transcendence.MumfordTate.J.PiOneSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Effective Deep

/-- **Exact adelic image**, including computation.

* The image theorem with the cover specified by its Hodge-theoretic
  universal property.
* Also, this specification agrees with the lattice of §J.1.
-/
structure Theorem : Prop extends Package (Geometric comparisonPP) (geoSeed comparisonPP) where
  lattice : AllSys (Geometric comparisonPP) (fun _ _ _ _ _ X =>
    PiCoverage (X.mt RI.hod) (fun t => X.T (.hod (t,1))))

end OAI.NumberTheory.Transcendence.MumfordTate.J
