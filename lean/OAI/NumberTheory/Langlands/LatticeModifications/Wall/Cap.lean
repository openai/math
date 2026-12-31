module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-!
# Full coordinate data of a needle's special fibre

On the special fibre the homogeneous form coordinates are equivariant
maps, including for mixed words. We use models of the cotangent bundles
based on `QC.free` so that the underlying maps are the same WP quotient.

We give the full input property `Dorsal` as well as a consequence
`Coordinates` for use with block formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}


namespace Tautological
open scoped Matrix

variable {k : Type} [CommRing k] {Y : Space k} {G : GD Y}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bundle (c : G.Coin ι) : EQC G where
  val := QC.free Y ι
  act {A _ _ a} _ :=
    let l := Finsupp.linearEquivFunOnFinite A A ι
    l.symm.toLinearMap.comp ((c.mat a).mulVecLin.comp l.toLinearMap)
  act_bij {A _ _ a} _ :=
    (Finsupp.linearEquivFunOnFinite A A ι).symm.bijective.comp
      ((GD.Coin.bijective_mulVec (c.unit a)).comp (Finsupp.linearEquivFunOnFinite A A ι).bijective)
  act_act _ _ _ e v := by
    rw [← e, c.comp]
    exact Finsupp.ext fun i => congrFun (Matrix.mulVec_mulVec ..) i
  map_act {_ _ _ _ _ _ a _} φ _ _ _ _ e v := by
    rw [← e, ← c.map]
    exact Finsupp.ext fun i => RingHom.map_mulVec φ.hom.toRingHom (c.mat a) _ i

def pack : QC.free Y ι ≅ QC.column Y ι where
  hom := QC.Hom.mk' (fun {A} _ => (Finsupp.linearEquivFunOnFinite A A ι).toLinearMap)
    (fun _ _ _ => rfl)
  inv := QC.Hom.mk' (fun {A} _ => (Finsupp.linearEquivFunOnFinite A A ι).symm.toLinearMap)
    (fun _ _ _ => Finsupp.ext fun _ => rfl)
  hom_inv_id := QC.hom_ext (by intros; exact Finsupp.ext fun _ => rfl)
  inv_hom_id := QC.hom_ext (by intros; rfl)

def iso (c : G.Coin ι) : bundle c ≅ c.eqc :=
  EQC.mkIso pack (by intros; rfl)


end Tautological

namespace Shape

/-- Free-model cotangent bundle. -/
def windrose (S : Shape R) (j : S.Panel) : EQC (S.gd 1) :=
  Tautological.bundle (S.cotangent j)

def windroseIso (S : Shape R) (j : S.Panel) : S.windrose j ≅ (S.cotangent j).eqc :=
  Tautological.iso ..

end Shape

namespace Ordnance.PeakBody

variable {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)

/-- Special groupoid. -/
abbrev G := X.farm.special.gd

abbrev L := X.P.hyper.pull X.farm.gdSp

lemma xi_eq : X.P.xi = f.unitSlope • EPicR.cls X.L := by
  rw [Needle.xi, EPicR.pull_cls]

lemma level : (1:ℕ∞) ≤ X.O.level := Order.one_le_iff_pos.mpr X.pos

abbrev one := X.farm.special.lowMap X.level

def E (j : S.Panel) : EQC X.G := (EQC.pull X.one).obj (S.windrose j)

def Eiso (j : S.Panel) : X.E j ≅ (EQC.pull X.one).obj (S.cotangent j).eqc :=
  (EQC.pull X.one).mapIso (S.windroseIso j)

def sight := X.farm.spIncl ≫ X.P.dir ≫ f.γ

def blocks (j) := WP.block (X.E j).val

def monomial (w : f.w.Word) : QC.word X.blocks w.1 ⟶ X.L.sheaf.val :=
  let q := WP.q f.w S.landForms
  (QC.pull X.sight).map ((QC.pull (WP.π ..)).map (WP.part _ _ w) ≫ q)

def blockAct {B : R.Alg} {x y : X.farm.special.space B} {a} (e : X.G.Edge a x y) (j) :
    (X.blocks j).obj x →ₗ[B] (X.blocks j).obj y :=
  LinearMap.prodMap LinearMap.id ((X.E j).act e)

/-- All WP form maps are equivariant. -/
def Dorsal : Prop :=
  ∀ {B : R.Alg} {x y : X.farm.special.space B} {a} (e : X.G.Edge a x y)
    (w : f.w.Word) (z),
    X.L.sheaf.act e ((X.monomial w).app x z) =
      (X.monomial w).app y (WordTensor.map (X.blockAct e) _ z)

/-- Coordinate input for the tangent block rules. -/
def Coordinates : Prop :=
  ∃ (u : EQC.unit X.G ⟶ X.L.sheaf)
    (c : ∀ j : S.Panel, EQC.word X.E (List.replicate (f.w.D / f.w.b j) j) ⟶ X.L.sheaf),
    (∀ j, Tangent.FiberPure (c j)) ∧
    ∀ x, x ∈ QC.surjLocus u.hom ∨ ∃ j, x ∈ QC.surjLocus (c j).hom

open Tangent

lemma E_rank (j : S.Panel) :
    (X.E j).val.HasRank ((S.profile j.1).step j.2).dim := by
  rw [← Step.card_upperIdx, ← Nat.card_eq_fintype_card]
  exact QC.free_hasRank ..

lemma block (b : CotangentLaw) (ho : S.RankOne)
    (M : Span X.G) (h : ∀ j, wt ((S.panelLine j).pull X.one) ∈ M)
    (j : S.Panel) :
    Block ((S.profile j.1).step j.2).dim
      (⟨_, h j⟩:M) (X.E j) where
  rank := X.E_rank j
  pow := (b S ho X.one M h j).pow
  quot i l e q hq := by
    let f := (EQC.pull i.g).mapIso (X.Eiso j)
    apply (b S ho X.one M h j).quot i l e (f.inv ≫ q)
    exact (QC.Surjective.of_isIso ((EQC.forget _).mapIso f).inv).comp hq

end Ordnance.PeakBody
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
