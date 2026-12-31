module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Notch
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Frozen battery merges a canonical stamp and the fixed tester.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}

namespace Rider
variable (c : Rider x U m Y)

def ice (Z : Face) (a : Battery c.M) : c.V where
  w i := (m.mark Z i).word ∪ c.y.w i
  width := c.y.width
  aux i := a i ⊗ₒ c.y.aux i

structure Cold (Z : Face) (a : Battery c.M) : Prop where
  ready : c.Ready
  age : Staffed x U m Z
  sub : Y ⊆ Z
  norm : Tendsto (fun i =>
     (m.station U Z).unit (m.mark Z) i * (c.M.bench i).rank (a i)) U.f (𝓝 1)

variable {c}

lemma Ready.cold (r : c.Ready) : c.Cold Y c.t.aux := by
  refine ⟨r, r.age, fun _ h => h, ?_⟩
  rw [← r.mast.mark]
  exact r.mast.normal.factor

lemma Ready.usage (r : c.Ready) : Usage U m.kit Y x.scenery.rolesTest c.y.w := by
  rw [← used _ ()]
  exact r.tester.usage

namespace Cold
variable {a : Battery c.M} (s : c.Cold Z a)
include s

lemma apart : ∀ᶠ i in U.f, Disjoint (m.mark Z i).word (c.y.w i) :=
  (s.age.finalMarker.later _ s.ready.usage.spare s.ready.usage.valid).mono fun _ h => h.disjoint.symm

lemma years : ∀ᶠ i in U.f, (c.ice Z a).year i = c.y.year i := by
  filter_upwards [s.apart] with i h
  change ((m.mark Z i).word ∪ _).width = _
  rw [Tokens.width_union h, Marker.width, zero_add]
  rfl

lemma normed : Tendsto (fun i =>
    (m.station U Z).unit (m.mark Z) i * (c.M.bench i).rank ((c.ice Z a).aux i)) U.f (𝓝 1) := by
  have t := s.norm.mul s.ready.rank
  rw [mul_one] at t
  apply t.congr'
  refine .of_forall fun i => ?_
  dsimp [ice]
  rw [Bench.rank_tensor, mul_assoc]

lemma spare : Spare U (fun i => (c.ice Z a).w i \ (m.mark Z i).word) := by
  refine s.ready.usage.spare.mono (.of_forall fun i z h => ?_)
  obtain ⟨u, n⟩ := Finset.mem_sdiff.mp h
  exact (Finset.mem_union.mp u).resolve_left n

lemma regular : (m.station U Z).Open (c.ice Z a).w := by
  have h := s.age.canon.normal
  have l : (m.station U Z).Open (fun i => (m.mark Z i).word) :=
    ⟨h.spare, s.age.finalMarker.valid.mono fun i v => Marker.regular v.1.2.1⟩
  have u := s.ready.usage
  exact l.union ⟨u.spare.roleSpare, u.regular⟩

lemma allowed : Allowed U m.kit Z (c.ice Z a).w :=
  s.age.canon.normal.allowed.union
    (s.ready.usage.toAllowed.enlarge (.of_forall fun _ => le_rfl) s.sub)

lemma wide : HasWidth U Z (c.ice Z a).w (c.ice Z a).width :=
  (s.ready.tester.approaches.enlarge s.sub).congr (s.years.mono fun _ h => h.symm)

lemma shape : ∀ᶠ i in U.f, deg ((c.ice Z a).w i) = deg (m.mark Z i).word + deg (c.y.w i) :=
  s.apart.mono fun _ h => deg_union h

end Cold
end Rider
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
