module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Pole.Radio

/-! # Receiver facing a year station -/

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
variable {a : Pole x U F m d s H} {b : Pole y V F n d s H}
variable {D : Type} [SmallCategory D]
variable {i : Mint H} {w : (σ → ℚ) → D ⥤ i.metal.C.Obj}
variable {X : (house x U F m).Obj ⥤ D} {Y : (house y V F n).Obj ⥤ D}

set_option backward.isDefEq.respectTransparency.types false in
/-- Reception of pole fees along an anchor leg X. -/
structure Headset (i : Mint H) (w : (σ → ℚ) → D ⥤ i.metal.C.Obj)
    (a : Pole x U F m d s H)
    (X : (house x U F m).Obj ⥤ D) where
  peer : Reception w (bundle d) X (a.watch i)
  cast : (bill x U F m).Cast
  draw : Render (bill x U F m) F.cone (a.coin i)

namespace Headset

abbrev picture (p : Headset i w a X) : a.Viewfinder i :=
  a.seen p.cast i p.draw

abbrev pinAt (p : Headset i w a X) (v) :=
  pin p.peer p.picture v

def Covers (p : Headset i w a X) (u : Headset i w b Y)
    (c : Contact a.log b.log) : Prop :=
  (c.post i.up).Lands p.peer u.peer p.picture u.picture

end Headset

theorem Audible.cover {c : Contact a.log b.log}
    (t : Audible α c) (leg : X ≅ α.h ⋙ Y) (u : Headset i w b Y)
    (h : Powered x U F m) (l : a.Lit) (g : i.Good 1) :
    ∃ p : Headset i w a X, p.Covers u c := by
  obtain ⟨r⟩ := h.draw (l.good g)
  obtain ⟨s,e⟩ := (t i g (a.seen h.cast i r) u.picture).receive leg u.peer
  exact ⟨⟨s,h.cast,r⟩,e.lands⟩

open Cache

lemma Pole.Lit.headset [PricingAPI] [ScannerLaw]
    (p : a.Lit) (h : Powered x U F m) (e : Sunny s) (g : i.Good 1) :
    ∃ j : Light (house x U F m) i.metal d,
      (Scanner.scan i.metal j).Good ∧
        Nonempty (Headset i (Scanner.scan i.metal j).read a (𝟭 _)) := by
  obtain ⟨j,k,r⟩ := p.radio h e g
  exact ⟨j,k,⟨fun t => (r t).some,h.cast,(h.draw (p.good g)).some⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
