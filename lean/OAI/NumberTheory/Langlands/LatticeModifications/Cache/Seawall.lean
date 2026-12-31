module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-!
# Cache through samples

Conclusion and toll hypotheses for the sample-crossing lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
namespace Seawall

open Supply PIT Emission Cuisine DG _root_.CategoryTheory Probe
open Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable (π : (W.bind Z).Reindex U) (h : Perch x U F G m)

abbrev slice (i) : Perch (x.pull (π.piece i)) (Z i) F G (m.pull (π.piece i)) :=
  ⟨h.toConfig.pull (π.piece i)⟩

abbrev tankX : BUP W (fun i => (slice π h i).X) :=
  (h.ex.repeatBook π F m .direct).bup

abbrev tankY : BUP W (fun i => (slice π h i).Y) :=
  (h.ey.repeatBook π G m .direct).bup

abbrev fx : h.X ⟶ (tankX π h).cat := (bareDepot K .direct).scan h.ex π F m
abbrev fy : h.Y ⟶ (tankY π h).cat := (bareDepot K .direct).scan h.ey π G m

section
variable {C D : DGCat.{0}} {c d : L → DGCat.{0}} [∀ i, Stable (c i)] [∀ i, Stable (d i)]
variable (R : BUP W c) (S : BUP W d) (f : C ⟶ R.cat) (g : D ⟶ S.cat)
variable {M : Type}

/-- A static comparison through a sample. -/
def Stone (r : Nick M C D) (p : ∀ i, Set (Nick M (c i) (d i))) : Prop :=
  ∃ a, ∃ b : Nick M R.pre S.pre, r.Square a f g ∧
    b.Square a (.mk R.q) (.mk S.q) ∧
    ∀ᶠ i in W.f, ∃ k ∈ p i, b.Square k (R.eval i).arr (S.eval i).arr

/-- Diagram comparison, with a lift for all indices. -/
def Surf {J : DG.Shape} (r : Nick M C (J ⤇ D))
    (p : ∀ i, Set (Nick M (c i) (J ⤇ d i))) : Prop :=
  ∃ (k : ∀ i, Nick M (c i) (J ⤇ d i)) (a : Nick M R.cat (J ⤇ S.cat))
    (b : Nick M R.pre (J ⤇ S.pre)),
    (∀ᶠ i in W.f, k i ∈ p i) ∧ r.Square a f (g.diag J) ∧
      b.Square a (.mk R.q) ((DMap.mk S.q).diag J) ∧
      ∀ i, b.Square (k i) (R.eval i).arr ((S.eval i).arr.diag J)

end

variable {π h} {M : Type} [GeneralizedBooleanAlgebra M]
variable (t : Trolley h M) (r : ∀ i, Trolley (slice π h i) M)

structure RayOK (s : ℕ → ℕ) (F : Face) (d : Daylot Unit) : Prop where
  ok : d.Ok F s
  pos : ∀ c, 0 < (d.stencil F).dir () c

def Tuned (d : Daylot Unit) (u : Unit → ℚ) (p : h.tX.Packet) : Prop :=
  h.tX.rank p = 1 ∧ h.tX.label p = (d.stencil F).label u

def DueS (d : Daylot Unit) : Prop :=
  ∃ z ∈ F.cone.tube, ∃ w ∈ G.cone.tube, ∀ u, ∃ c : ℝ,
    ∀ᶠ i in W.f, ∀ p, Tuned d u p →
      ((r i).rack.SAt p).Both (fun f => (DMap.mk f).Toll
        ((slice π h i).vX.P.price z) ((slice π h i).vY.P.price w) c)

abbrev Rod (h : Perch x U F G m) (d : Daylot Unit) :=
  h.tX.Pencil d.degree (d.stencil F)

variable (π) in
def Retook (p : h.tY.Packet) (i : L) (q : (slice π h i).tY.Packet) : Prop :=
  q.val = ⟨p.val.box.retake (π.piece i), p.val.tag.retake (π.piece i)⟩

variable [RoofLaw]

/-- Conclusion; request `swing` for a chosen positive ray. -/
structure Ready (s : ℕ → ℕ) : Prop where
  swing (d) : RayOK s F d → DueS r d → t.Safe ∧
    ∃ p : Rod h d, Surf (tankX π h) (tankY π h) (fx π h) (fy π h) (t.rack.SOn p.arm)
      (fun i => Set.range fun q : Rod (slice π h i) d => (r i).rack.SOn q.arm)
  static (d) : RayOK s F d → DueS r d → ∀ u p, Tuned d u p →
    Stone (tankX π h) (tankY π h) (fx π h) (fy π h) (t.rack.SAt p)
      (fun i => {a | ∃ q, Tuned d u q ∧ a = (r i).rack.SAt q})
  tap (p : h.tY.Packet) (D : ∀ i, Set (slice π h i).tY.Packet)
      (z z' : F → ℂ) (c : ℝ) :
    t.Safe → t.HotY p → z ∈ F.cone.tube → z' ∈ F.cone.tube →
    (∀ᶠ i in W.f, ∃ q ∈ D i, Retook π p i q ∧ (r i).HotY q ∧
      ((r i).rack.T q).Both (fun f => (DMap.mk f).Toll
        ((slice π h i).vX.P.price z) ((slice π h i).vX.P.price z') c)) →
    Stone (tankX π h) (tankX π h) (fx π h) (fx π h) (t.rack.T p)
      (fun i => (r i).rack.T '' D i)

end Seawall
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
