module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge

/-! # Enlargement post and refitting a perch -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F G : Face} {m : S.Records}

abbrev bridge (h : Perch x U F G m) : h.X ⟶ h.Z :=
  x.enlarge U h.A h.C .direct F m

/-- Change record only. -/
abbrev repoint (h : Perch x U F G m) (n : S.Records) : Perch x U F G n :=
  ⟨h.toConfig⟩

/-- Wear the X-layout and gaps of `c`; keep Y-layout. -/
abbrev refit (h : Perch x U F G m) (c : Config x) : Perch x U F G m :=
  ⟨{ c with B := h.B }⟩

abbrev fitting (h : Perch x U F G m) (c : Config x) : h.X ⟶ (refit h c).X :=
  x.enlarge U h.A c.A .direct F m

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
variable {F' G' : Face} {n : T.Records}

/-- The three slot arrows in a full move. -/
structure Arrows (h : Perch x U F G m) (h' : Perch y V F' G' n) where
  X : h.X ⟶ h'.X
  Y : h.Y ⟶ h'.Y
  Z : h.Z ⟶ h'.Z

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
