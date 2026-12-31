module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stern
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Beat

/-! # Calibrated performances -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {α : house x U F m ⟶ house y V F n}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {a : Pole x U F m d s H} {b : Pole y V F n d s H}
variable {Z : DGCat.{0}}

/-- Scanner and bandstand, explicitly from a good mint. -/
structure Organ (Z : DGCat.{0}) (d : σ → ℕ) (H : Heart) where
  i : Mint H
  j : Z ⟶ Probe.cat ℚ d i.metal.C
  complete : LengthComplete H.C
  good : i.Good 1
  scan : (Scanner.scan i.metal j).Good

abbrev Organ.band (c : Organ Z d H) : Bandstand (Scanner.scan _ c.j) H where
  ink := c.i.lift
  complete := c.complete
  good := c.scan

/-- In particular gives a cache duet, with literal ticks and licenses. -/
structure Recital (L : house x U F m ⟶ Z) (R : house y V F n ⟶ Z)
    (p : Beat a b) (o : Permit (x.machine m)) (r : Permit (y.machine n)) where
  organ : Organ Z d H
  A : Cache.Tour organ.band L (a.flute o)
  D : Cache.Tour organ.band R (b.flute r)
  bridge : A.Bridge D (p.gate o r)

/-- Availability for arbitrary honest licenses. -/
def Music (α : house x U F m ⟶ house y V F n)
    (c : Carriers α) (p : Beat a b) : Prop :=
  ∀ ⦃o r⦄, Honest x U F m o → Honest y V F n r →
    ∃ h : Recital α (𝟙 _) p o r, Stern c h.A h.D (p.gate o r)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
