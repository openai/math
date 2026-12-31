module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.GD.Fresh

/-!
# Layer regularity, API

`LandAPI`: elementary geometry of the spaces. `CrownAPI`: dimension
bound for stable subsets and positivity of widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Filter _root_.CategoryTheory Space

namespace Layer

variable {R : Roster} {S : Shape R} (O : Layer S)

/-- Special fibre as a stage. -/
abbrev land : Special O := Stage.trivial O.spAct

def raw : ℕ := O.level * S.nEntries

lemma overhead_eq : S.overhead O.level + S.dim = (O.raw : ℤ) := by
  simp [S.overhead_add_dim, raw]

structure Habit : Prop where
  closed : ClosedImm O.spIncl
  range : Set.range (ptMap O.spIncl) = O.genericᶜ
  normal : NormalP O.space
  pure : PureDim O.space (O.raw + 1)
  dim : DimLE O.space ((O.raw : ℤ) + 1)
  dense : Dense O.generic
  chart_sp : Charted O.sp
  normal_sp : NormalP O.sp
  pure_sp : PureDim O.sp O.raw
  dim_sp : DimLE O.sp O.raw

structure Gilded : Prop where
  pos : 1 ≤ O.level
  tiled : O.land.gd.Tiled
  price {w} : S.ValidWidth w → O.land.hrz w ∈ O.land.gd.positive

end Layer


variable {R : Roster} (S : Shape R)

class LandAPI : Prop where
  habit {O : Layer S} : O.Valid → O.Habit
  fresh {X : Space R.k} {q : X ⟶ S.inputs} {l : ℕ}
    (p : Reframe l q) : p.gd.Fresh
  flat {X : Space R.k} {q : X ⟶ S.inputs} {l : ℕ}
    (p : Reframe l q) : Flat p.gd.src
  normal {X : Space R.k} {q : X ⟶ S.inputs} {l : ℕ}
    (p : Reframe l q) : Charted X → NormalP X → NormalP p.gd.arr

  wind {X : Space R.k} : Charted X → Charted (X ×ₛ S.inputs) ∧
    IsOpenMap (ptMap (prod.fst (X:=X) (Y:=S.inputs))) ∧
    (NormalP X → NormalP (X ×ₛ S.inputs))

lemma Shape.hasWidth : ∃ w, S.ValidWidth w :=
  ⟨fun j => principalWidth j.2,fun _ => inBand_principalWidth (Fact.out : R.p.Prime).one_lt⟩

class AscendAPI : Prop where
  lift {O P : Layer S} {D : Setting R} {r : Reading D O} {s : Reading D P}
    {f : O.Map P} : f.Reads r s → O.Valid → P.Valid → ∀ A : ValEnv R.k,
      IsAlgClosed A.K → Function.Surjective (f.map.app (A := A.R))

class CrownAPI : Prop where
  short {O : Layer S} (Y : Special O) {d : ℕ} :
    1 ≤ O.level → Charted Y.space →
      DimLE Y.space (S.overhead O.level + d) → Y.gd.Short d
  eventually_gilded : ∀ᶠ l in atTop, ∀ ⦃O : Layer S⦄, O.Valid → l ≤ O.level → O.Gilded

variable {S}

lemma Layer.Valid.habit [LandAPI S] {O : Layer S} (h : O.Valid) : O.Habit :=
  LandAPI.habit h

lemma Layer.Map.Reads.lift [AscendAPI S]
    {O P : Layer S} {D : Setting R} {r : Reading D O} {s : Reading D P}
    {f : O.Map P} (h : f.Reads r s) (ho : O.Valid) (hp : P.Valid) (A : ValEnv R.k)
    (ha : IsAlgClosed A.K) : Function.Surjective (f.map.app (A := A.R)) :=
  AscendAPI.lift h ho hp A ha

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
