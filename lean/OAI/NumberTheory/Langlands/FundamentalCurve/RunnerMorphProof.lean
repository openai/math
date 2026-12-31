module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph.RunnerBack
import OAI.NumberTheory.Langlands.RunnerMorphOps

/-! # Transport of the phase -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

private theorem ambient {R : Arith} [Full R] [HaveTiltTrick] {P : PrimePlaces R}
    {s} (places : P.ValidOn s) (hi : s.Infinite) :
    R.Ambient := by
  let e := hi.natEmbedding
  exact HaveTiltTrick.ambient (fun n => P.place (e n)) fun i j hij =>
    places.coprime (e i).property (e j).property (Subtype.val_injective.ne (e.injective.ne hij))

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {S : Arith} {Q : PrimePlaces S} {f : Map R S}
variable [R.Full] [S.Full] [TapeMap.PhaseAPI] [HaveTiltTrick]

theorem PhaseMorph.extend (h : l.UnitPhase m)
    (str : f.Strong) (place : ∀ a, f.place (P.place a) = Q.place a)
    (valid : Q.ValidOn t.uses) :
    PhaseMorph f l m (l.map f Q) (m.extend f Q) := by
  have hi := infinite_of_isSparse_compl h.tape.sparse
  have := ambient h.tape.places hi
  have := ambient valid hi
  have hm : f.Matches P Q t.uses :=
    ⟨str, h.tape.places, valid, fun _ => place _⟩
  exact ⟨h, ⟨TapeMap.PhaseAPI.phase_map hm h.toPhase,
    TapeMap.TapeAPI.full_map hm h.full, h.mult⟩, str, place, rfl, rfl, fun _ _ => rfl⟩

theorem RunnerMorph.extend (h : l.UnitPhase m) (hs : s.Valid)
    (str : f.Strong) (place : ∀ a, f.place (P.place a) = Q.place a)
    (valid : Q.ValidOn t.uses) :
    RunnerMorph f l m s (l.map f Q) (m.extend f Q) (fun a => f.cT.mapUnit (s a)) :=
  ⟨PhaseMorph.extend h str place valid, hs, hs.post f.toTMap, fun _ => rfl⟩

end

theorem valid_canonical {R S : Arith} [S.Full] [HaveCanSpec]
    (f : Map R S) {P : PrimePlaces R} {u} (h : P.ValidOn u) :
    (PrimePlaces.canonical (fun a => f.place (P.place a))).ValidOn u where
  weight hp := h.weight hp
  coprime hp hq ne := (f.coprime_iff rfl rfl).mpr (h.coprime hp hq ne)
  spec {p} _ := HaveCanSpec.good (f.place (P.place p))

theorem RunnerMorphAPI.of_transport
    [TapeMap.PhaseAPI] [HaveTiltTrick] [HaveCanSpec] [EvalMPAPI] :
    RunnerMorphAPI where
  forward h hs := fun str =>
    ⟨_, _, _, _, _, RunnerMorph.extend h hs str (fun _ => rfl)
      (valid_canonical _ h.tape.places)⟩
  back h _ large ret := (RunnerMorph.back_self h.left h.left_valid h.strong large ret).mono
    (fun r self => h.of_seq self r.strong)

end OAI.NumberTheory.Langlands.FundamentalCurve
