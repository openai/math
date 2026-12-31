module

public import OAI.NumberTheory.Langlands.OC.Prism.PrismCarry
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.TwistBaseChangeLub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reshape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-!
# Prism for a strong map
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Prism

def strong {R S : Arith} (m : Arith.Map R S) (hm : m.Strong) : Prism R S 1 where
  send _ := m.bundle
  map _ _ _ _ := m.g.map
  neutral _ A := (hm.neutral_bundle_iff A).mpr
  rank _ A := by rw [one_pow, mul_one]; exact m.rank_eq A.gen
  id _ A := m.g.map_aid _
  add _ _ _ _ := m.g.map_add
  seq _ _ _ _ _ := m.g.map_seq
  unit := m.gT.unit
  mul _ _ _ _ := m.gT.mul _ _
  fits_unit := ⟨⟨_, m.unit_hom⟩, ⟨_, m.unit_inv⟩⟩
  fits_mul _ _ A B := ⟨⟨_, m.mul_hom A B⟩, ⟨_, m.mul_inv A B⟩⟩
  tensor _ _ _ _ _ _ := m.gT.mul_nat
  assoc _ _ _ A B C := m.gT.assoc A.gen B.gen C.gen
  braid _ _ A B := m.gT.braid A.gen B.gen
  lUnit _ A := m.gT.lunit A.gen
  rUnit _ A := m.gT.runit A.gen
  twist := m.twist
  twist_add := m.twist_add
  mono := m.twist_mono
  degree := m.deg_twist fun X => by rw [m.deg_eq X, one_mul]
  lub := m.lub_twist
  budget _ := m.budget

theorem strong_matches {A B : Base} {m : Arith.Map A.R B.R} (hm : m.Strong)
    (h : A.Preserves B m) : Matches (strong m hm) where
  path F v a := by
    rw [div_one]
    exact Arith.Twist.ext ((m.reshape (h.place F v)).path rfl)
  scalar x := by
    rw [← h.scalar x, B.R.unit.map_seq (m.bundle A.R.unit),
      (m.bundle A.R.unit).map_seq (m.bundle A.R.unit),
      m.bundle_map, m.unit_inv, m.unit_hom]
    rfl
