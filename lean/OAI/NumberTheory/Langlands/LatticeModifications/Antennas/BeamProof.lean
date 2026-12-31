module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.BeamLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Blink

/-! # Beam provisioning -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Cache Emission PIT Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {π : U.Branch V}
variable {P : Projector (x.lot U F m) (y.lot V F n) π}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

variable {p : x.Buttons} {q : y.Buttons} {t : ℕ → ℕ} {k : Shift x π y}

lemma beam_leg (h : k.Air p q t F m n 1)
    (w : Fixture _ (pos x U F m) (x.lot U F m).includeGraph)
    (b : Bell K .direct) :
    LensLeg (k.projector F m n) ((bareDepot K .direct).emit k F m n) :=
  ⟨b.emits h,h.plugged,w⟩

variable [DayLaw] [Bare.Hand] [PairMintLaw] [Forge.DialLaw]

lemma beam_dial (h : k.Air p q t F m n 1) {L : Daylot σ} (l : L.Ok F t) :
    Nonempty (LensDial (k.projector F m n) L.degree (L.stencil F)) := by
  obtain ⟨a⟩ := h.blink l
  obtain ⟨b⟩ := h.couplet
  let z := a.snap h b
  have u := b.right h
  rw [div_one] at u
  refine ⟨⟨_,z.left.calibrated⟩,⟨_,z.right.calibrated⟩,
    b.src,b.tgt,b.left,u,z.ok h,?_⟩
  exact Projector.sync z.cue z.cut _ _

theorem beam (h : k.Air p q t F m n 1)
    (w : Fixture _ (pos x U F m) (x.lot U F m).includeGraph)
    (b : Bell K .direct) :
    Beam t (k.projector F m n) ((bareDepot K .direct).emit k F m n) :=
  ⟨beam_leg h w b,beam_dial h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
