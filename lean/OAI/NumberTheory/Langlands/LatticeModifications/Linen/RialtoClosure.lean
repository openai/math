module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeIntro
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine
public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Shawl
import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Skinny
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! Closure for Linen.Shawl (call as `loom (c.trim z) t.writ` for a Tiara t). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen

open AG Wall
open scoped Concrete

public theorem loom {R : Roster} {S : Shape R} {c : S.Center}
    (z : c.profile.Marker c.a R.k) {B : Regalia S.Panel} (h : z.Writ c.idx B) :
    Exhibit z c.idx ⟨c.ermine.poly * B.poly⟩ (A.pull z.ι ∘ z.high c.idx) := by
  have := Rialto.CourtAPI.proved
  have := chowField R.k R.p
  exact shawl z h

open _root_.CategoryTheory PowerSeries

public theorem grain {R : Roster} {S : Shape R} {c : S.Center}
    {Y : Space R.k} (f : Y ⟶ c.profile.castSpace c.a R.k) :
    c.ermine.normal (fun j => C (c1 ((c.profile.castLine c.a R.k (c.idx.symm j)).pull f)) * X) (-1) =
      let g := f ≫ c.profile.castVelvet c.a R.k
      ∏ b, ∏ i, ∏ j ∈ Finset.Ioi i, ch (QC.homObj (grade g b i) (grade g b j).obj) := by
  have := chowField R.k R.p
  exact half f

public theorem tiny {R : Roster} {S : Shape R} {c : S.Center}
    {z : c.profile.Marker c.a R.k} {p : Regalia S.Panel}
    {τ : Type} [Fintype τ] {u : τ → c.profile.Panel}
    (t : Stamp z u) (hp : Fits z c.idx p) :
    ∃ q, Fits z c.idx q ∧ Tiny (c.idx ∘ u) q := by
  have := chowField R.k R.p
  exact shrink t hp

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
