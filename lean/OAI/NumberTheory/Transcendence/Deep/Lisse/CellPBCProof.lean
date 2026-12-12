module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Deep.Et.LocTower
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Cell PBC via dévissage and continuity
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Cell

attribute [local irreducible] Et.pull Et.post CxSh.sectionCx CxSh.god

universe u

namespace CellPBCProof

variable [EtProperBaseChange.{u}] {T : Scheme.{0}} {A : Cell (SFT T)}

theorem strict {S : Scheme.{0}} {B : Cell (SFT S)}
    {g : S ⟶ T} {f : Along B A g} (hf : f.IsCart) (hp : ∀ i, IsProper (A.X i).π)
    {x : T} {y : S} (hx : IsStrictCenter x) (hy : IsStrictCenter y) (h : g y = x)
    {M : Type u} [AddCommGroup M] (ht : IsAddTorsion M) :
    (f.pullCet M).Qiso := by
  refine (hf.qiso_pull_iff (Et.bc g M)).mpr (A.qiso_cohNat fun i => ?_)
  have : IsProper (A.X i).π := hp i
  have r := EtProperBaseChange.qiso ((A.X i).cart g).pb hx hy h ht
  exact r

variable (x : T.GeomPt) {B : Cell (SFT (Sp x.Ω))} {f : Along B A x.hom}
  (hf : f.IsCart) (hp : ∀ i, IsProper (A.X i).π)
  {R : Type u} [Ring R] (ht : IsAddTorsion R)

include hf hp ht

theorem fiber (n : ℤ) :
    Function.Bijective
      (((isCart_bc A x.locMap).lift f x.locPt.hom x.locPt_locMap).pullHet R n) := by
  refine strict ((isCart_bc A _).isCart_lift hf _ x.locPt_locMap)
    (fun i => ?_) x.strict_loc (isStrictCenter_field (K := x.Ω) default) rfl ht n
  exact MorphismProperty.of_isPullback ((A.X i).cart x.locMap).pb (hp i)

variable [EtCellContinuous.{u}] {n : ℤ}

attribute [local irreducible] Along.pullHet
attribute [local implicit_reducible] WithTop.recTopCoe

theorem spread (b : B.Het R n) :
    ∃ (D : Type) (_ : CommRing D) (g : Sp D ⟶ T) (_ : Etale g)
      (y : Sp x.Ω ⟶ Sp D) (e : y ≫ g = x.hom) (a : (A.bch g).Het R n),
      ((isCart_bc A g).lift f y e).pullHet R n a = b := by
  obtain ⟨c, rfl⟩ := (fiber x hf hp ht n).surjective b
  obtain ⟨i, a, rfl⟩ := EtCellContinuous.surj x.locTower x.locProj
    (fun _ _ => x.locProj_nat) (isCart_bc A x.locMap) c
  refine ⟨x.locRingTower.obj i, _, x.locProj i, x.locProj_etale i.property,
    (x.locLiftAt i).hom, (x.locLiftAt i).fac, a, ?_⟩
  rw [← LinearMap.comp_apply,
    ← Along.pullHet_comp' _ _ _ _ (x.locPt_locTower i)]
  refine congrArg (fun l : Along _ _ _ => l.pullHet R n a) ?_
  apply (isCart_bc A (x.locProj i)).hom_ext
  simp

theorem spread_eq {a b : A.Het R n} (h : f.pullHet R n a = f.pullHet R n b) :
    ∃ (D : Type) (_ : CommRing D) (g : Sp D ⟶ T) (_ : Etale g)
      (y : Sp x.Ω ⟶ Sp D) (_ : y ≫ g = x.hom),
      (A.bc g).pullHet R n a = (A.bc g).pullHet R n b := by
  have : (A.bc x.locMap).pullHet R n a = (A.bc x.locMap).pullHet R n b := by
    apply (fiber x hf hp ht n).injective
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← Along.pullHet_comp' _ _ _ _ x.locPt_locMap, Along.IsCart.lift_comp']
  obtain ⟨i, hi⟩ := EtCellContinuous.eq_bc x.locTower x.locProj
    (fun _ _ => x.locProj_nat) (isCart_bc A x.locMap) this
  exact ⟨x.locRingTower.obj i, _, x.locProj i, x.locProj_etale i.property,
    (x.locLiftAt i).hom, (x.locLiftAt i).fac, hi⟩

end CellPBCProof

public theorem EtCellPBC.assemblyStep [EtProperBaseChange.{u}] [EtCellContinuous.{u}] :
    EtCellPBC.{u} where
  strict := CellPBCProof.strict
  spread hf hp _ _ ht _ b := CellPBCProof.spread (.of _) hf hp ht b
  spread_eq hf hp _ _ ht _ _ _ h := CellPBCProof.spread_eq (.of _) hf hp ht h

end OAI.NumberTheory.Transcendence
