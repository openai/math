module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Dose
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Dial

/-! # Literal horizontal steps -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records} {G : Face} {h : Perch x U F G m}
variable {d : Unit → ℕ} {s : Lab.Stencil Unit F}

abbrev stop (h : Perch x U F G m) (p : h.tX.Packet) : h.Step p p := ⟨_,.id _⟩

lemma stop_arrow (p : h.tX.Packet) : (stop h p).arrow = 𝟙 p := rfl

lemma any_step {p q : h.tX.Packet} (f : p ⟶ q) :
    ∃ a : h.Step p q, a.arrow = f :=
  ⟨⟨_,h.program.go_rep f⟩,h.program.arrow_rep f⟩

variable (h) (a : Dial h.ex U F m d s) {i j : Probe.Line ℚ d}

abbrev hop (f : i ⟶ j) :
    h.Step (a.pencil.f.obj i) (a.pencil.f.obj j) :=
  ⟨a.reel.map f,a.calibrated.go f⟩

lemma hop_arrow (f : i ⟶ j) : (hop h a f).arrow = a.pencil.f.map f := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
