module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.RailLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle

/-! # Railway supply -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Probe Emission Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F : Face} {m n : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

open Lab

variable [DayLaw] [SealLaw] [BookLaw]
variable {p : x.Buttons} {t : ℕ → ℕ} {r : ℝ}

lemma rail_iso (h : x.Incl U p t F m n r) :
    Nonempty ((pos x U F m).post (x.next U .direct F m F n).h ≅
      (pos x U F n).pre (h.admission .direct).includes.graph) :=
  ⟨Graph.Rep.isoPre (h.admission .direct).gen.some (row x U F m)⟩

lemma rail_leg (h : x.Incl U p t F m n 1) :
    InclLeg (x.next U .direct F m F n) where
  inc := (h.admission .direct).includes
  linked := ⟨(h.admission .direct).at_here.shows,rail_iso h,fun _ => rfl⟩
  setup := h.src.choose_spec.prod.toSetup
  atLeft a := ⟨h.src.choose_spec.atMark.placed h.src.choose_spec
    a.calibrated.toRuns.accepts,a.calibrated⟩
  scaled := by
    have v := h.aug.scaled h.src.choose_spec h.tgt.choose_spec.sound
    rwa [inv_one] at v

variable [Forge.DialLaw]

omit [SealLaw] [BookLaw] in
lemma rail_dial (h : x.Incl U p t F m n 1) {L : Daylot σ} (l : L.Ok F t) :
    Nonempty (InclDial x U F m n L.degree (L.stencil F)) := by
  let : Encodable σ := Encodable.ofCountable _
  let a := h.src.choose_spec
  let b := h.tgt.choose_spec
  let k := a.prod.toSetup
  refine Replica.of_twin
    ⟨_,(a.beacon l).calibrated⟩ ?_ (a.mate b h.aug l k).calibrated
  exact ⟨(a.slider b h.aug l k).reel,fun _ => rfl⟩

omit [Serre.Available] in
theorem railLaw : RailLaw where
  railway h := ⟨rail_leg h,rail_dial h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
