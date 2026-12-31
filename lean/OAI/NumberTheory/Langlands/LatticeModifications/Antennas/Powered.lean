module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Pole
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Radiant

/-! # Powered years -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}

variable (x U F m) in
abbrev value (z) := (x.venue U .direct F m).P.price z

/-- Clear axis directions: the probe is priced everywhere. -/
abbrev Sunny (s : Lab.Stencil σ F) :=
  s.route.Enters (Lab.orthant σ) F.cone

/-- Annual resources for hearing contacts. -/
structure Powered (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) : Prop where
  complete {z} : z ∈ F.cone.tube → (value x U F m z).DirectComplete
  cord {z} : z ∈ F.cone.tube → Cord (value x U F m z) (pos x U F m)
  cast : (bill x U F m).Cast
  draw {i} : i.Good 1 → Nonempty (Render (bill x U F m) F.cone i)
  radiates {σ : Type} [Fintype σ] {d} {s : Lab.Stencil σ F} (a : Dial x U F m d s) :
    Sunny s → ∀ i, i.Good 1 →
    Radiant (x.venue U .direct F m) s (lineView (bill x U F m) F.cone a i)
      ((logbook _ a).post i.up)

abbrev Reach (α : house x U F m ⟶ house y V F n) : Prop :=
  ∀ ⦃z⦄, z ∈ F.cone.tube → α.Shows (value x U F m z) (value y V F n z) 1

namespace Pole

abbrev Lit (a : Pole x U F m d s H) : Prop := a.via.Scales 1

variable {a : Pole x U F m d s H} {i : Mint H}

lemma Lit.good (p : a.Lit) (g : i.Good 1) : (a.coin i).Good 1 :=
  g.pull_one p

lemma Lit.glow (p : a.Lit) (g : i.Good 1) (e : Sunny s) (h : Powered x U F m) :
    Radiant (x.venue U .direct F m) s (a.watch i) (a.log.post i.up) :=
  (h.radiates a.dial e _ (p.good g)).pre (row x U F m)

end Pole

variable {a : Pole x U F m d s H} {b : Pole y V F n d s H}

/-- Hear a yoke on any resolving sparse pair. One probe price suffices. -/
theorem audible_yoke [PricingAPI] [PrismLaw]
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α)
    {G G' : Graph} {u : G.Map (net x U F m)} {v : G'.Map (net y V F n)}
    (res : (pos x U F m).Resolves u)
    {r : Signal G G'} (full : r.Full) (z : r.Yoke (a.log.pre u) (b.log.pre v))
    (c : r.Carry (((pos x U F m).pre u).post α.h) ((pos y V F n).pre v)) :
    Audible α (Contact.yoke u v z) := by
  obtain ⟨w,hw⟩ : (upper (ι := σ)).Nonempty := ⟨fun _ => Complex.I,fun _ => by simp⟩
  have hw' : w ∈ (Lab.orthant σ).tube := hw
  have hz := e.maps hw'
  intro i g A B
  exact ((pa.glow g e hx).clear g.metal hw hz).hear
    ((pb.glow g e hy).clear g.metal hw hz) (h hz)
    (Cord.small (hx.cord hz) res) full (z.post i.up) c A B

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
