module

public import OAI.NumberTheory.Langlands.NSASpool

/-!
# Spooling tensor functors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter

variable {I : Type*} (U : UFrame I) {N : I → Ac} [∀ i, Tensor (N i)]
variable (S : ∀ i, SpoolData (N i))

def spoolIso (X Y : U.spool S)
    (e : ∀ i, IsoA (U.spoolEval S i X) (U.spoolEval S i Y)) : IsoA X Y where
  hom := U.spoolMor S X Y fun i => (e i).hom
  inv := U.spoolMor S Y X fun i => (e i).inv
  hom_inv := U.spool_ext S fun i => (e i).hom_inv
  inv_hom := U.spool_ext S fun i => (e i).inv_hom

-- Direct pointwise. For arbitrary family TFuns.
variable {D : Ac} [Tensor D]

@[instance_reducible]
def toSpool (F : ∀ i, TFun D (N i))
    (h : ∀ X, ∃ c, ∀ᶠ i in U.f, (S i).mass (F i X) ≤ c) : TFun D (U.spool S) where
  obj X := ⟨fun i => F i X, h X⟩
  map f := U.spoolMor S _ _ fun i => (F i).map f
  map_add f g := U.spool_ext S fun i => (F i).map_add f g
  map_aid X := U.spool_ext S fun i => (F i).map_aid X
  map_seq f g := U.spool_ext S fun i => (F i).map_seq f g
  mul X Y := U.spoolIso S _ _ fun i => (F i).mul X Y
  unit := U.spoolIso S _ _ fun i => (F i).unit
  mul_nat f g := U.spool_ext S fun i => (F i).mul_nat f g
  assoc X Y Z := U.spool_ext S fun i => (F i).assoc X Y Z
  braid X Y := U.spool_ext S fun i => (F i).braid X Y
  lunit X := U.spool_ext S fun i => (F i).lunit X
  runit X := U.spool_ext S fun i => (F i).runit X

/-- Strict precomposition with evaluation. -/
@[instance_reducible]
def afterEval (i : I) (F : TFun (N i) D) : TFun (U.spool S) D where
  toAF := (U.spoolEval S i).toAF.seq F.toAF
  mul X Y := F.mul (U.spoolEval S i X) (U.spoolEval S i Y)
  unit := F.unit
  mul_nat f g := F.mul_nat ((U.spoolEval S i).map f) ((U.spoolEval S i).map g)
  assoc X Y Z := F.assoc (U.spoolEval S i X) (U.spoolEval S i Y) (U.spoolEval S i Z)
  braid X Y := F.braid (U.spoolEval S i X) (U.spoolEval S i Y)
  lunit X := F.lunit (U.spoolEval S i X)
  runit X := F.runit (U.spoolEval S i X)

variable {M : I → Ac} [∀ i, Tensor (M i)] (T : ∀ i, SpoolData (M i))
variable (F : ∀ i, TFun (N i) (M i))
variable (h : ∀ i X, (T i).mass (F i X) = (S i).mass X)

/-- Pointwise tensor functor. Object, arrow and tensor constraint
components are definitionally as expected on applying `spoolEval`. -/
@[instance_reducible]
def spoolMap (h : ∀ i X, (T i).mass (F i X) = (S i).mass X) :
    TFun (U.spool S) (U.spool T) :=
  U.toSpool T (fun i => U.afterEval S i (F i)) fun X =>
    let ⟨c,hc⟩ := X.2
    ⟨c,hc.mono fun i hi => (h i _).trans_le hi⟩

theorem spoolMap_eval (X : U.spool S) (i : I) :
    U.spoolEval T i (U.spoolMap S T F h X) = F i (U.spoolEval S i X) := rfl

theorem spoolMap_mass (X : U.spool S) :
    (U.spoolMass T).mass (U.spoolMap S T F h X) = (U.spoolMass S).mass X :=
  tendsto_nhds_unique (U.tendsto_spoolMass T _)
    ((U.tendsto_spoolMass S X).congr fun i => (h i _).symm)

end OAI.NumberTheory.Langlands.UFrame
