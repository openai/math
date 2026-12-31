module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.AG.Cup.API

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

/-!
# Counting with the individual marked-point stabilizer

Use on any raw/screen stage as in Soundings (effective-point leaf),
with one of the inherited actions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open Topology.Langlands

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}
  {X : Space R.k}

/-- Package to talk about marked points up to reframing (`RootPt` vocab).
Raw map definitionally `f`. -/
def plainRaw {l : ℕ} {P : Reframe.Raw S l X} {f : X ⟶ S.atlas l}
    (e : P.Equivariant (S.atlasAct l) f) : Special (Layer.plain S l) where
  space := X
  input := S.zeroInput X
  act := P
  map := {
    app := fun x => ⟨((0 : R.Coord _), f.app x), rfl⟩
    naturality := fun φ _ => Subtype.ext (Prod.ext
      (map_zero (core.map R.p φ).hom).symm (f.naturality ..)) }
  equivariant := {
    le := le_rfl
    inputs := fun _ => rfl
    action := fun _ _ _ => Subtype.ext (Prod.ext rfl (e.action ..))
  }

def here {P : Reframe.Raw S O.level X} {f : X ⟶ O.sp}
    (e : P.Equivariant O.spAct f) : Special O :=
  ⟨X, f, S.zeroInput X, P, e⟩

/-- As in `Shape.action_cart` (raw), lift the action through the
cartesian arrow map to get an equivariant action. -/
lemma action_screen {H : GD X} {f : X ⟶ O.sp} {F : H.Map O.spAct.gd f}
    (h : Cup.Cart F) :
    ∃ P : Reframe.Raw S O.level X, P.Equivariant O.spAct f ∧
      ∀ {A : R.Alg} (x : X A) (a : S.Actor O.level A) (ha : a.Fits 0),
        ∃ b : H.arr A, H.src.app b = x ∧ (F.arr.app b).actor = a ∧
          H.tgt.app b = P.act a x ha := by
  obtain ⟨P, _, k⟩ := S.action_cart (h.trans O.equivariant_spBase.actor_cart)
  have lift {A : R.Alg} (x : X A) (a : S.Actor O.level A) (ha : a.Fits 0) :
      ∃ b : H.arr A, H.src.app b = x ∧ (F.arr.app b).actor = a ∧
        H.tgt.app b = P.act a x ha := by
    obtain ⟨b, hs, e, ht⟩ := k x a ha
    exact ⟨b, hs, (Shape.Actor.lower_refl _).symm.trans e, ht⟩
  refine ⟨P, Reframe.equivariant_mk (fun _ => rfl) ?_, fun x a ha => lift x a ha⟩
  intro A a x ha
  obtain ⟨b, hs, e, ht⟩ := lift x a ha
  rw [← ht, ← F.tgt]
  exact O.spAct.act_congr e ((F.src b).trans (congrArg _ hs))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

structure Registered (S : Shape R) : Prop where
  vol {O : Layer S} [NeZero O.level] {Y : Special O}
      (x : RootPt Y (baseAlg R.k)) :
    IsCO x.stabilizer ∧ 0 < R.Haar.real x.stabilizer
  raw {l : ℕ} [NeZero l] {X : Space R.k} {H : GD X} {f : X ⟶ S.atlas l}
      (stage : Cup.Stage (S.gd l) H f) (dim : DimLE X (S.overhead l)) (irred : IrreducibleSpace X.Pt)
      {P : Reframe.Raw S l X} (e : P.Equivariant (S.atlasAct l) f)
      (x : RootPt (plainRaw e) (baseAlg R.k)) (z) :
    (S.rawDegree l).cup.app H f [] z =
      S.wingNumber f z x.pt / R.Haar.real x.stabilizer
  screen {D : Setting R} {O : Layer S} [NeZero O.level] (ho : O.Valid)
      (r : Reading D O) {ν : D.Trace} (hv : D.Balanced ν)
      {X : Space R.k} {H : GD X} {f : X ⟶ O.sp}
      (stage : Cup.Stage O.spAct.gd H f) (dim : DimLE X (S.overhead O.level))
      (irred : IrreducibleSpace X.Pt)
      {P : Reframe.Raw S O.level X} (e : P.Equivariant O.spAct f)
      (x : RootPt (here e) (baseAlg R.k)) (z) :
    (r.rate ν).cup.app H f [] z =
      ν.amount (x.event r) * S.wingNumber (f ≫ O.spBase) z x.pt / R.Haar.real x.stabilizer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
