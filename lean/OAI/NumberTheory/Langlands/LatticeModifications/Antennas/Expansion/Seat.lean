module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Headset
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion

/-! # Expansion compatibility -/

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
variable {D : Type} [SmallCategory D]
variable {i : Mint H} {w : (σ → ℚ) → D ⥤ i.metal.C.Obj}
variable {X : (house x U F m).Obj ⥤ D} {Y : (house y V F n).Obj ⥤ D}

namespace Expansion

variable {r : Expansion x U} {r' : Expansion y V}
variable {a : Pole r.plus U F m d s H} {b : Pole r'.plus V F n d s H}
variable {P : (house r.plus U F m).Obj ⥤ D} {Q : (house r'.plus V F n).Obj ⥤ D}

/-- Small and large anchors report isomorphically on every grain. -/
def Paired (u : Headset i w (r.base a) X) (p : Headset i w a P) : Prop :=
  ∀ v, (u.pinAt (r.back v)).Same (p.pinAt v)

theorem seat [PricingAPI] [PrismLaw] {δ : house x U F m ⟶ house r.plus U F m}
    (p : Headset i w a P)
    (l : Linked δ r.push) (sy : Sunny s)
    (hx : Powered x U F m) (hy : Powered r.plus U F m)
    (h : a.Lit) (leg : X ≅ δ.h ⋙ P) (g : i.Good 1) :
    ∃ u : Headset i w (r.base a) X, Paired u p := by
  obtain ⟨u,c⟩ := (r.audible l sy hx hy h).cover leg p hx h g
  refine ⟨u,fun v => ?_⟩
  obtain ⟨j,e⟩ := c (r.back v)
  refine ⟨j,?_⟩
  intro t H K
  refine (e t H K).trans ?_
  exact congrArg (_ ≫ ·) (i.up.map_id _)

/-- Reframe contact points at either space. -/
abbrev rebased (c : Contact a.log b.log) :
    Contact (r.base a).log (r'.base b).log where
  Pt := c.Pt
  left v := r.back (c.left v)
  right v := r'.back (c.right v)
  iso := c.iso

variable {u : Headset i w (r.base a) X} {p : Headset i w a P}
variable {v : Headset i w (r'.base b) Y} {q : Headset i w b Q}

/-- The smaller space reports matched fees. -/
lemma Paired.cover (t : Paired u p) (s : Paired v q)
    {c : Contact a.log b.log} (e : p.Covers q c) :
    u.Covers v (rebased c) :=
  fun j => Pin.readsIso_swap (t (c.left j)) (s (c.right j)) (e j)

/-- Smaller-space anchors see the edges of the larger. -/
lemma Paired.edge (t : Paired u p) {g h} (e : (net r.plus U F m).edge g h) :
    (u.pinAt (r.back g)).Reads (u.pinAt (r.back h))
      (fun t _ _ => i.up.map (a.log.stroke e (bundle d t))) :=
  Pin.reads_swap (t g) (t h) ⟨_,pin_edge _ _ e⟩

end Expansion
end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
