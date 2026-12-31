module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth
public import OAI.NumberTheory.Langlands.Theta
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Layout
import OAI.NumberTheory.Langlands.BallField
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Every classical parameter returns an integral face
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

variable (m : Booth S F A)

/-- Projective return takes place over the untilt valuation ring. -/
abbrev cash := Untilt m.t.primitive

abbrev offer : F.W →+* m.cash :=
  m.t.theta.comp WB.of

private lemma leg : Leg m.t.mer m.t.theta := by
  refine ⟨?_,m.t.theta_surjective,m.t.theta_eq_zero⟩
  have h := m.t.mer_unit.isRegular
  constructor
  · intro x y e
    exact MF.ofWB_injective (h.1 (by simpa only [map_mul] using congrArg MF.ofWB e))
  · intro x y e
    exact MF.ofWB_injective (h.2 (by simpa only [map_mul] using congrArg MF.ofWB e))

def imprint {B : Type} [CommRing B] (k : F.W →+* B) (x : m.I → B) :=
  Pose.cast m.s.levels (m.s.pose (k.comp m.f) x)

private lemma shear (x y : m.I → F.osc.WB)
    (eq : m.imprint m.offer (m.t.theta ∘ x) = m.imprint m.offer (m.t.theta ∘ y)) (i) :
    (m.sing F.osc x i).string = (m.sing F.osc y i).string := by
  obtain rfl := m.c.eq i
  rw [sing_i, sing_i, pen_osc]
  apply Pose.play_eq MF.ofWB_injective m.leg rfl
  rw [outfit_map, outfit_map, outfit, outfit, Pose.cast_mul, Pose.cast_mul]
  exact congrArg _ eq

lemma sync_copy (x : m.I → F.osc.WB) (y : m.I → F.W)
    (eq : m.imprint m.offer (m.t.theta ∘ x) = m.imprint m.offer (m.offer ∘ y)) :
    m.Sync x (m.face y) := fun i =>
  (m.sync y i).trans (m.shear _ _ eq i).symm

abbrev Scripts := m.I → m.cash

lemma comes_home (z : m.Scripts) :
    ∃ p, m.imprint m.offer z = m.imprint m.offer (m.offer ∘ p) := by
  let k : F.W →+* unitBall m.cash := Untilt.eval m.t.primitive
  let j := algebraMap (unitBall m.cash) m.cash
  have factor : j.comp k = m.offer := RingHom.ext fun a => (m.t.theta_of a).symm
  have : IsFractionRing (unitBall m.cash) m.cash :=
    inferInstanceAs (IsFractionRing (integers m.cash) m.cash)
  have mem : m.imprint (j.comp k) z ∈ m.s.troupe (j.comp (k.comp m.f)) := ⟨z,rfl⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := m.proper (k.comp m.f) mem
  rw [Pose.map_cast, m.s.map_pose] at hy
  change m.imprint (j.comp k) (j ∘ y) = m.imprint (j.comp k) z at hy
  choose p hp using fun i => Untilt.eval_surjective m.t.primitive (y i)
  have ey : j ∘ y = (j.comp k) ∘ p := funext fun i => congrArg j (hp i).symm
  rw [ey,factor] at hy
  exact ⟨p,hy.symm⟩

/-- The portrait of an arbitrary affine parameter over the untilt. -/
def portrait (z : m.Scripts) : m.C.Strings :=
  m.face (m.comes_home z).choose

lemma home (z : m.Scripts) : ∃ y, m.portrait z = m.face y :=
  ⟨_,rfl⟩

lemma sync_portrait (x : m.I → F.osc.WB) :
    m.Sync x (m.portrait (m.t.theta ∘ x)) :=
  m.sync_copy x _ (m.comes_home _).choose_spec

lemma portrait_offer (x : m.I → F.W) :
    m.portrait (m.offer ∘ x) = m.face x :=
  (m.sync_portrait (WB.of ∘ x)).unique (m.sync x)

lemma portrait_int (x : m.I → ℤ) :
    m.portrait (fun i => x i) = m.face (fun i => x i) := by
  rw [← portrait_offer]
  exact congrArg m.portrait (funext fun i => (map_intCast _ _).symm)

lemma in_showplace (z : m.Scripts) {v d}
    (n : m.C.Near (.const d) v (m.portrait z)) : v ∈ m.showplace d := by
  obtain ⟨y,h⟩ := m.home z
  rw [h] at n
  exact ⟨y,n⟩

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
