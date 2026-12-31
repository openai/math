module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PMSkiff

/-! Spectator attachment certificates (at one year). -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Coat
open scoped Ac

variable {b : Bench} (p : Lamp b) (d : Medium b.A)
variable (Z : b.N) {X Y X' Y' : b.N}

/-- Bridge for comparing two projection problems. -/
structure Hitch
    (f : Mor X Y) (u : p.Cut X) (v : p.Cut Y)
    (g : Mor X' Y') (u' : p.Cut X') (v' : p.Cut Y') where
  src : IsoA (X ⊗ₒ Z) X'
  tgt : IsoA (Y ⊗ₒ Z) Y'
  src_ink : d.admits (b.F.iso src)
  tgt_ink : d.admits (b.F.iso tgt)
  comm : src.hom ≫ₐ g = f ▷ₐ Z ≫ₐ tgt.hom
  left : (p.eval.map src.hom).push (p.wr u Z) = u'
  right : (p.eval.map tgt.hom).push (p.wr v Z) = v'

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D] {c : Challenge M d}

namespace KSkiff

variable (c) (o : Office M D) {p : Paper M.R} (v : p.Storage)
variable (b : TestCase M D) (r : Region M) (n : ℕ)

abbrev HitchYear (i : I) :=
  let u := short c o v b r n
  let w := long c o v b r n
  Hitch (o.lamp i) (p.ink i).toMedium (b.stamp.aux i)
    (u.pr i) (u.hold i) (u.head i).q.hi (w.pr i) (w.hold i) (w.head i).q.hi

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
