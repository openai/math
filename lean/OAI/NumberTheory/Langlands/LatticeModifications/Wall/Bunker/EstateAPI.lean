module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Prizes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.SoundLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Tucked

/-!
# Estate tilings: interface

Use `[EstateAPI G]` where `G : Ground`.
This is the boundary for geometry giving tiles, as distinct from
the elementary convex and payment properties in `Estate.Lease`, `SoundLease`
(which don't need `EstateAPI`).
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG

class EstateAPI (G : Ground) : Prop where
  tiler
    {I : Type} [Fintype I] [DecidableEq I] {S : Shape (.mk G I)}
    {σ τ : Type} [Finite σ] [Finite τ] {B : Bunker S}
    {E : B.Estate σ} {D : B.Ledger} :
    E.Sound → D.Paid → ∀ i p, (E.prices (τ := τ) D i p).Tiler
  mix
    {I : Type} [Fintype I] [DecidableEq I] {S : Shape (.mk G I)}
    {J : Type} [Fintype J] [DecidableEq J] {T : Shape (.mk G J)}
    {σ τ : Type} [Finite σ] [Finite τ] {A : Bunker S} {B : Bunker T}
    {E : A.Estate σ} {F : B.Estate τ} {D : A.Ledger} {D' : B.Ledger}
    {c : E.Channel F} :
    E.Sound → D.Paid → F.Sound → D'.Paid → c.Good →
    (c.road D D').Mixable

namespace Estate

variable {σ τ : Type}

section
variable {R : Roster} {S : Shape R} {B : Bunker S}
variable {E : B.Estate σ} {D : B.Ledger}

lemma Sound.tucked (s : E.Sound) (D : B.Ledger) :
    (E.orchard D).Tucked := s.limit

lemma free_of_horizontal (h : ∀ x, E.wide x → ∃ i, E.L i x ∈ (B.M i).special.gd.weak) :
    (E.orchard D).Free := by
  intro x w
  obtain ⟨_, hx⟩ := h x w
  exact weak_hor hx

variable [EstateAPI R.toGround] [Finite σ]

lemma Sound.tiler [Finite τ] (s : E.Sound) (p : D.Paid) (i pigment) :
    (E.prices (τ := τ) D i pigment).Tiler :=
  EstateAPI.tiler s p i pigment

lemma Sound.mixable (s : E.Sound) (p : D.Paid) :
    (E.orchard D).native.Mixable :=
  EstateAPI.mix s p s p s.native_good

end

variable {G : Ground} [EstateAPI G]
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {A : Bunker S} {B : Bunker T} [Finite σ] [Finite τ]
variable {E : A.Estate σ} {F : B.Estate τ}
variable {D : A.Ledger} {D' : B.Ledger}

lemma Channel.Good.mixable {c : E.Channel F} (h : c.Good)
    (s : E.Sound) (p : D.Paid) (s' : F.Sound) (p' : D'.Paid) :
    (c.road D D').Mixable :=
  EstateAPI.mix s p s' p' h

end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
