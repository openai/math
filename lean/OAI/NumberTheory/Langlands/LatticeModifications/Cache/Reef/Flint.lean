module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Seawall
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tread

/-!
# Stones from surf

The static S assertion follows from swing by taking a port.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine DG _root_.CategoryTheory Seawall Probe Filter

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable {π : (W.bind Z).Reindex U} {h : Perch x U F G m}
variable {t : Trolley h M} {r : ∀ i, Trolley (slice π h i) M}

class PebbleLaw : Prop where
  s_iso
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {h : Perch x U F G m} {p s}
    (v : h.ValidAt p s)
    (t : Trolley h M) {d u} {a b : h.tX.Packet}
    (ha : Tuned d u a) (hb : Tuned d u b) :
    Nonempty (t.rack.SAt a ≅ t.rack.SAt b)

variable {d : Daylot Unit}

lemma tuned (p : Rod h d) (u) :
    Tuned d u (p.f.obj (bundle d.degree u)) :=
  ⟨p.rank u,p.label u⟩

variable [RoofLaw]

lemma port_tune (t : Trolley h M) (p : Rod h d) (u) :
    port (t.rack.SOn p.arm) (corner d.degree u) = t.rack.SAt (p.f.obj (bundle d.degree u)) := by
  unfold port Rack.SOn Rack.SAt
  rw [← Nick.post_comp]
  exact congrArg _ (dot_restring p h.Y u)

abbrev Swung (t : Trolley h M) (r : ∀ i, Trolley (slice π h i) M) (d : Daylot Unit) :=
  t.Safe ∧
    ∃ p : Rod h d, Surf (tankX π h) (tankY π h) (fx π h) (fy π h) (t.rack.SOn p.arm)
      (fun i => Set.range fun q : Rod (slice π h i) d => (r i).rack.SOn q.arm)

theorem Swung.stone [PebbleLaw] {p s} (v : h.ValidAt p s)
    (swing : Swung t r d) {u a} (ha : Tuned d u a) :
    Stone (tankX π h) (tankY π h) (fx π h) (fy π h) (t.rack.SAt a)
      (fun i => {b | ∃ q, Tuned d u q ∧ b = (r i).rack.SAt q}) := by
  obtain ⟨_,q,k,A,B,wet,h₀,h₁,h₂⟩ := swing
  refine ⟨_,_,?_,port_square h₁ (corner d.degree u),?_⟩
  · have e := port_square h₀ (corner d.degree u)
    rw [port_tune] at e
    exact ⟨Nick.postIso (PebbleLaw.s_iso v t ha (tuned q u)).some _ ≪≫ e.some⟩
  · refine wet.mono fun i hi => ⟨_,?_,port_square (h₂ i) (corner d.degree u)⟩
    obtain ⟨z,hz⟩ := hi
    exact ⟨_,tuned z u,(congrArg (port · (corner d.degree u)) hz.symm).trans (port_tune _ _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
