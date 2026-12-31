module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-! # From recital to duet -/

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

variable {Z : DGCat.{0}} {L : house x U F m ⟶ Z} {R : house y V F n ⟶ Z}

abbrev Recital.duet {p : Beat a b} {o r} (h : Recital L R p o r) :
    Duet L R :=
  ⟨_,_,_,_,_,_,h.A,h.D,h.bridge⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
