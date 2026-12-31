module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeqEval
import OAI.NumberTheory.Langlands.SeqUnit

/-!
# Composition and comparison for runner morphisms
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections

theorem Valid.post {R S : Arith} {s : Scalar R} (h : s.Valid)
    (f : Arith.TMap R S) :
    Valid (R := S) (fun a => f.cT.mapUnit (s a)) where
  add a b := by rw [h.add, TFun.mapUnit_add]
  mul a b := by rw [h.mul, TFun.mapUnit_seq]
  one := by rw [h.one, TFun.mapUnit_aid]

end OAI.NumberTheory.Langlands.ED.Scalar

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable {T : Arith} {P₂ : PrimePlaces T} {t₂ : Tape P₂ L}
variable {l₂ : t₂.Label G} {m₂ : PrimeMotion P₂ G} {s₂ : Scalar T}
variable {g : Map S T}

variable [EvalMPAPI]

theorem PhaseMorph.id (h : l.UnitPhase m) :
    PhaseMorph (Map.id R) l m l m :=
  ⟨h, h, Map.id_strong _, fun _ => Map.id_place _, rfl, rfl,
    fun _ e => by rw [Map.id_eval]⟩

theorem RunnerMorph.id (h : l.UnitPhase m) (hs : s.Valid) :
    RunnerMorph (Map.id R) l m s l m s :=
  ⟨PhaseMorph.id h, hs, hs, fun _ => Map.id_c_mapUnit _⟩

theorem PhaseMorph.seq (h : PhaseMorph f l m l' m')
    (k : PhaseMorph g l' m' l₂ m₂) :
    PhaseMorph (f.seq g) l m l₂ m₂ := by
  refine ⟨h.left, k.right, h.strong.seq k.strong,
    fun a => f.seq_place_eq g (h.place a) (k.place a),
    h.uses.trans k.uses, h.retained.trans k.retained, ?_⟩
  intro a ha e
  rw [f.seq_eval g (h.place a) (k.place a), h.motion ha]
  exact k.motion (h.retained ▸ ha) e

theorem RunnerMorph.seq (h : RunnerMorph f l m s l' m' s')
    (k : RunnerMorph g l' m' s' l₂ m₂ s₂) :
    RunnerMorph (f.seq g) l m s l₂ m₂ s₂ := by
  refine ⟨h.toPhaseMorph.seq k.toPhaseMorph, h.left_valid, k.right_valid, fun a => ?_⟩
  rw [f.seq_c_mapUnit, h.scalar, k.scalar]

theorem PhaseMorph.of_seq (h : PhaseMorph f l m l' m')
    (k : PhaseMorph (f.seq g) l m l₂ m₂) (str : g.Strong) :
    PhaseMorph g l' m' l₂ m₂ := by
  have places (a) : g.place (Q.place a) = P₂.place a := by
    rw [← h.place, ← f.seq_place, k.place]
  refine ⟨h.right, k.right, str, places, h.uses.symm.trans k.uses,
    h.retained.symm.trans k.retained, ?_⟩
  intro a ha e
  have hm : a ∈ m.retained := h.retained.symm ▸ ha
  rw [← h.motion hm, ← f.seq_eval g (h.place a) (places a), k.motion hm]

theorem RunnerMorph.of_seq (h : RunnerMorph f l m s l' m' s')
    (k : RunnerMorph (f.seq g) l m s l₂ m₂ s₂) (str : g.Strong) :
    RunnerMorph g l' m' s' l₂ m₂ s₂ := by
  refine ⟨h.toPhaseMorph.of_seq k.toPhaseMorph str, h.right_valid, k.right_valid, fun a => ?_⟩
  rw [← h.scalar, ← f.seq_c_mapUnit, k.scalar]

theorem PhaseMorph.laws (h : PhaseMorph f l m l' m') :
    Set.EqOn m.law m'.law m.retained := by
  intro a ha
  have mp := f.eval_mp (h.place a)
  have motion : m.h a ∘ f.eval (P.place a) (Q.place a) = m'.h a :=
    funext (h.motion ha)
  rw [m.law_eq_map a (h.left.motion.measurable a).aemeasurable,
    m'.law_eq_map a (h.right.motion.measurable a).aemeasurable]
  unfold PrimePlaces.law
  rw [← mp.map_eq, Measure.map_map (h.left.motion.measurable a) mp.measurable, motion]

variable [SetupPricesAPI] [RatesAPI]

theorem PhaseMorph.rates [R.Full] [S.Full] (h : PhaseMorph f l m l' m') :
    SameRates l l' :=
  RatesAPI.compare h.left.prices h.right.prices h.retained h.laws

theorem Runner.rates (h : Runner p f l m l' m') : SameRates l l' :=
  letI := h.left.arith
  letI := h.right.arith
  h.phaseMorph.rates

end OAI.NumberTheory.Langlands.FundamentalCurve
