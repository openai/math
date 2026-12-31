module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude

/-!
# A third access variant from a point of dimension one
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}

/-- The marked point is already tracing a curve, and not purely vertically. -/
structure Tracing {A : R.Alg} [IsDomain A] (x : RootPt Y A) : Prop where
  curve : dimCl (point x.pt ⊥) = 1
  pad : ∃ σ : S.atlas O.level ⟶ S.atlas ⊤, σ.app (x.badge.low O.level) = x.badge.data
  thin (W : Space R.k) (f : W ⟶ S.atlas O.level) :
    Charted W → DimLE W (S.overhead O.level) → ClosedImm f →
    (S.gd O.level).Stable (Set.range (ptMap f)) →
    point (x.badge.low O.level) ⊥ ∈ Set.range (ptMap f) →
    dimCl (point (x.badge.low O.level) ⊥) = 0

class ThirdAccessAPI (R : Roster) : Prop where
  access {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Special O}
    (v : O.Valid) (hy : Charted Y.space) (s : Y.gd.Pixel) (c : CompactSupport s)
    (high : S.Altitude O.level)
    (prop : PQPProper (s.inc ≫ Y.map))
    {D : Setting R} (r : Reading D O) (d : D.Stone)
    {A : R.Alg} [PerfectRing A R.p] [IsDomain A] (vA : VClosed A)
    (x : RootPt Y A) (event : d ∈ x.event r)
    (hx : ∀ P, point x.pt P ∈ s.set) (room : Tracing x)
    (bank : (Z : Space R.k) → (Z ⟶ Y.space) → Prop)
    (cover : ∀ y ∈ s.set, ∃ Z f, bank Z f ∧ PQPChart f ∧ y ∈ Set.range (ptMap f)) :
    ∃ (K : CFF.FunctionField R.k) (T : Finset K.Places) (b : BG Y K T),
      T.Nonempty ∧ point b.gen.pt ⊥ ∈ s.set ∧ d ∈ b.event r ∧ Moving b ∧
      (∃ w, w ∉ T ∧ ∃ (p : K.Loc w ⟶ A), Function.Injective p ∧
         ∃ a h, x.act a h = (b.sat w).map p) ∧
      (∃ Z f, bank Z f ∧ b.main.pt ∈ Set.range f.app)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
