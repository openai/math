module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark.Peg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
public import OAI.NumberTheory.Langlands.AG.BlowupBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
# Core geometry input for the exchange construction

Fuel consists of a model with two effective vertical stamps for
each hot slot. One cuts out a canonical ideal, and together they
split a scalar (the peg). In the unary case require more:
the model is just blowing up this ideal and its two wings are
certified via `Cloak`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle.Hot

variable {r : S.Rattle} (z : r.Hot)

variable {A : Ordnance S} (o : r.Spark A) {C : R.Alg}

/-- Center ideal for a hot slot, on the raw atlas times trait line. -/
def hub : QIdeal (Layer.plain S 1).space where
  val x := z.burr zero_lt_one ((core.proj R.p _).hom (o.peg z x.1))
    ((S.page 1).app x.2)
  naturality φ x := by
    erw [burr_map, ← (S.page 1).naturality]
    congr 1
    rw [show o.peg z (((Layer.plain S 1).space.map φ x).1) =
        R.line.map φ (o.peg z x.1) from (o.map_peg ..).symm]
    exact congrArg (fun g => g.hom (o.peg z x.1)) (core.map_proj R.p φ)

variable {Y : Space R.k}

lemma hub_power (x : (Layer.plain S 1).space C) :
    (core.proj R.p _ x.1)^o.order z.i ∈ (z.hub o).val x := by
  rw [hub]
  dsimp only [Spark.peg]
  erw [burr_eq,map_pow]
  exact Ideal.subset_span (Set.mem_insert _ _)

lemma hub_good (f : Y ⟶ (Layer.plain S 1).space) :
    ptMap f ⁻¹' (Layer.plain S 1).generic ⊆ ((z.hub o).pull f).good := by
  rw [Layer.generic_eq _ A.T]
  intro p
  induction p using Pt.inductionField with | point K x =>
    rw [Set.mem_preimage,ptMap_point, Set.mem_compl_iff,QC.Sec.zeroSet_field]
    intro hx le
    have h := le (z.hub_power o (f.app x))
    exact pow_ne_zero (o.order z.i) hx h

lemma hub_scalar [IsEmpty z.Strand] (x : (Layer.plain S 1).space C) :
    (z.hub o).val x = Ideal.span {(core.proj R.p _ x.1) ^ o.order z.i} := by
  rw [hub]
  dsimp only [Spark.peg]
  erw [burr_of_empty,map_pow]

variable {M N : Model (Layer.plain S 1) A.T}

def Burns (M : Model (Layer.plain S 1) A.T) : Prop :=
  ∃ c : Coal M.param (o.order z.i), c.u.ideal = (z.hub o).pull M.map

lemma Burns.pull {z : r.Hot} {o : r.Spark A}
    (h : z.Burns o M) {a : N.space ⟶ M.space}
    (ha : N.act.Equivariant M.act a) (w : a ≫ M.map = N.map) : z.Burns o N := by
  obtain ⟨c,e⟩ := h
  refine ⟨⟨c.u.pull ha.map,c.v.pull ha.map,?_⟩, ?_⟩
  · intro C x
    have hp : M.map.app (a.app x) = N.map.app x :=
      congrArg (Hom.app · x) w
    refine (c.mul (a.app x)).trans ?_
    change Ideal.span {(core.proj R.p _ (M.map.app (a.app x)).1)^_} = _
    rw [hp]
    rfl
  · change c.u.ideal.pull a = _
    rw [e, ← w]
    rfl

end Shape.Rattle.Hot

namespace Shape.Rattle

variable {r : S.Rattle} {A : Ordnance S} {o : r.Spark A}

/-- A model and pairs of stamped forms for all hot slots. -/
structure Fuel {r : S.Rattle} {A : Ordnance S} (o : r.Spark A) where
  M : Model (Layer.plain S 1) A.T
  coal : (z : r.Hot) → Coal M.param (o.order z.i)

/-- Fuel in good standing. -/
structure Fuel.Sound (f : Fuel o) : Prop where
  valid : o.Valid
  polarized : f.M.Polarized
  loose : f.M.Loose A.N
  cold : (∀ i, (r.tip i).info = none) → f.M = A.trivial _
  ideal (z : r.Hot) : (f.coal z).u.ideal = (z.hub o).pull f.M.map
  solo (z : r.Hot) : r.Solo z.i z.a →
    IsBlowup (z.hub o) f.M.map ∧
    ∃ c : Cloak f.M ⟨o.order z.i, valid.pos _ _ z.h⟩,
      c.e = (f.coal z).u ∧ c.b = (f.coal z).v

end Shape.Rattle

class FuelAPI (R : Roster) : Prop where
  exists_sound {S : Shape R} {r : S.Rattle} {A : Ordnance S} {o : r.Spark A} :
    o.Valid → ∃ f : Shape.Rattle.Fuel o, f.Sound

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
