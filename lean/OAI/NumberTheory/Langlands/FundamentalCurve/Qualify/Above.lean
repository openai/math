module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Twice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Persistence after ultrapowers: proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Filter TapeMap

theorem stepUp (U : UFrame ℕ) [U.CI] (R : Arith) [Full R] [Trimmed R]
    [LimitsAPI] [DiagonalAPI] :
    ∃ (T : Arith) (m : Map R T), StepUp U m ∧ m.Strong := by
  obtain ⟨T,L,s,l,f,t,_,_,st,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  exact ⟨T,m,⟨f,t,st,L,s,l,⟨d⟩⟩, d.strong⟩

theorem primeAbove_matches {R T : Arith} [Full T] {m : Map R T} (hm : m.Strong)
    {P : PrimePlaces R} {s} (hp : P.ValidOn s) :
    m.Matches P (primeAbove m P) s where
  strong := hm
  source := hp
  target := {
    weight := hp.weight
    coprime := fun h k ne => (m.coprime_iff rfl rfl).mpr (hp.coprime h k ne)
    spec := fun _ => Place.canSpec_good _ }
  eq _ := rfl

theorem ambientOfCofinite [HaveTiltTrick] {R : Arith} [Full R]
    {P : PrimePlaces R} {s} (hp : P.ValidOn s) (h : s ∈ cofinite) : Ambient R := by
  have ht := frequently_cofinite_mem_iff_infinite.mp
    (Eventually.frequently (show ∀ᶠ i in cofinite, i ∈ s from h))
  let f := ht.natEmbedding s
  exact HaveTiltTrick.ambient (fun i => P.place (f i))
    (fun _ _ ne => hp.coprime (f _).property (f _).property
      fun e => ne (f.injective (Subtype.ext e)))

theorem twice [HaveTiltTrick] [LimitsAPI] [DiagonalAPI]
    [CoreMapAPI] [PhaseAPI] [CoreAPI] (h : Jet.PhaseTheorem) : Twice := by
  intro U _ R _ _
  obtain ⟨S,a,aa,sa⟩ := stepUp U R
  have := aa.1
  have := aa.2.1
  obtain ⟨T,b,bb,sb⟩ := stepUp U S
  have := bb.1
  refine ⟨S,T,a,b,aa,bb, ?_⟩
  intro m
  have sm : m.Strong := sa.seq sb
  refine ⟨sm, ?_⟩
  intro P L t hc ht G _ _ _ _ _ _ _ _ l d p Q k e
  have hm : m.Matches P Q t.uses := primeAbove_matches sm p.tape.places
  have := ambientOfCofinite hm.source hc
  have := ambientOfCofinite hm.target hc
  have hf := TapeAPI.full_map hm ht
  have hp := PhaseAPI.phase_map hm p
  refine ⟨hm, hf, hp, (h hf hp).slots, ?_⟩
  have w := (hp.motion.sample hp.horizon).action
  dsimp [e]
  rw [PrimeMotion.sample_extend] at w ⊢
  have hn : m.Matches P Q d.sample.uses := d.sample_uses.symm ▸ hm.mono p.subset
  intro A
  refine ⟨(sm.neutral_iff _).mpr, m.rank_eq _, fun X => ?_⟩
  refine ⟨?_, m.rk_g_sub _, sm.d A X, fun hx => ?_⟩
  · rintro ⟨u, rfl⟩; exact ⟨_, m.fiber_sub A u⟩
  refine ⟨CoreMapAPI.core hn hx, fun z => ?_⟩
  simpa only [hx.act_one] using
    (w.eq_act (CoreMapAPI.family hn hx.family) z).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
