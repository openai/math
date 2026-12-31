module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Powered
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner

/-! # Scanner at an entering dial -/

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

open Cache Filter

namespace Pole

variable (a : Pole x U F m d s H) (i : Mint H)

abbrev showAt (t : σ → ℚ) :=
  a.watch i ⋙ (evaluation _ _).obj (bundle d t)

variable {a i}

lemma Lit.radio [PricingAPI] [ScannerLaw]
    (p : a.Lit) (h : Powered x U F m) (e : Sunny s) (g : i.Good 1) :
    ∃ j : Light (house x U F m) i.metal d,
      (Scanner.scan i.metal j).Good ∧
        ∀ t, Nonempty ((Scanner.scan i.metal j).read t ≅ a.showAt i t) := by
  obtain ⟨j,z,⟨v⟩⟩ := (p.glow g e h).glow
  refine ⟨j,ScannerLaw.good g.metal (fun w hw =>
    ⟨_,_,h.complete (e.maps hw),(z hw (e.maps hw)).shows g.metal⟩),fun t => ?_⟩
  exact ⟨Functor.isoWhiskerRight v ((evaluation _ _).obj (bundle d t))⟩

lemma Lit.live (p : a.Lit) (h : Powered x U F m) (e : Sunny s)
    (g : i.Good 1) (v) :
    ∀ᶠ t in atTop, a.log.live v (bundle d t) :=
  (p.glow g e h).pos.live v

end Pole

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
