module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Bullet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.Actual

/-!
# Actual era at the classic stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas Bullet
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {I : Type} {U : UFrame I} (o : Outpost B)
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : I → Terrain l y} {t : Terrain l y}
variable {A : Badges} {z : I → Badge → ℕ} {f : Face}

abbrev artist : Vocalist B.rates o.p o.C := ⟨o.tuner,o.geo,o.choir,o.rep,o.vocal⟩

abbrev realStock (T : I → Terrain l y) :
    Stock (fun _ : I => actual o) l y := fun i => Shed.actual (artist o) (T i)

lemma realPurse : purse _ (realStock o T) = Tender.actual o T := rfl

lemma realVisible (T : I → Terrain l y) (i : I) :
    (actual o).Visible (realStock o T i) where
  toSound := Shed.actual_sound (artist o) (T i)
  seen _ _ := ⟨_,rfl⟩

lemma realTier (t : Terrain l y) :
    Shed.tier (realStock o T) z A = (Terrain.land T t z).Allows A :=
  Shed.tier_actual (fun _ => artist o) T t z A

lemma realPaid (h : Terrain.Paid o T t U z A) :
    (cap _ (realStock o T) A z).Paid U (Shed.tier (realStock o T) z A) (t.sched.harvest A) := by
  rw [realTier o t]
  exact h

lemma realVolume (h : Terrain.Climate U f T t) (ha : Terrain.On U f A z) :
    Volume _ (realStock o T) A U (t.sched.harvest A) :=
  (h.valid ha).s.harvest

lemma realFunds (h : Terrain.Climate U f T t)
    (g : ∀ A z, Tender.Rate U f A z →
      (Terrain.cap o T t z A).Valid U ∧ (Terrain.cap o T t z A).Efficient U ∧
      Terrain.Paid o T t U z A) :
    Funds _ (realStock o T) U f where
  visible := realVisible o T
  solvent A z ha := by
    obtain ⟨v,e,p⟩ := g _ _ ha
    exact ⟨_,realVolume o h ha.toOn,v,e,realPaid o p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Place
