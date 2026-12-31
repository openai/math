module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab.Recovery
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Flexible

/-!
# Pressure recovery over compact parameter ranges

Consequence of the bulletin. Uses that in the studio,
the measurements are independent of which cluster point is examined.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {w : Word l}
  [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G]
  {f : Festival B P R}
  {r : Run I w} {q : Filter I}

theorem Run.Tour.recoveryWith [q.NeBot] (h : r.Tour q)
    {tier : ℕ → Set (ArrayPose (r.station.poses w.a))}
    (mono : Monotone tier)
    (hyp : ∀ U : UFrame I, U.f ≤ q → ∀ d, (r.atShift d).Valid U.f →
      (studio S f p).Sampled (r.atShift d).station d.word.a tier U.f d.word.volume) :
    (studio S f p).Recovery r.station w.a tier q r.rate := by
  apply Lab.recovery_of_ultrafilter mono
  intro U le
  obtain ⟨d,v⟩ := h U le
  refine ⟨v.ci,_,?_,v.rate⟩
  intro c hc ε hε
  obtain ⟨xs,g⟩ := hyp U le d v c hc ε hε
  exact ⟨xs,fun s hs => g s
    ⟨hs.positive,hs.grows,hs.long.imp_right fun z => ⟨z.pos,z.ratio⟩⟩⟩

/-- The uniform conclusion applies in every regime in which
limiting words are well-defined through ultrafilters, with
the *current* rate rather than a limiting value. -/
theorem Run.Tour.recovery [q.NeBot] (h : r.Tour q) (u : w.Unary) (b : Bank)
    (bulletin : ∀ z : Word l, (studio S f p).Bulletin z) :
    (studio S f p).Recovery r.station w.a (b.tier r.station w.a) q r.rate := by
  apply h.recoveryWith (b.tier_mono ..)
  intro U _ d v
  rw [← r.tier d b]
  exact (bulletin d.word).growing _ (r.atShift d) u v b

/-- Enabling flatness for the whole tour.
The station used at a refinement may differ in its limiting
data; Allowed suffices for flexibility there.
Here `pays` is an arbitrary Allowed span hypothesis. -/
theorem Run.Tour.flat (h : r.Tour q) {s} (pays : (studio S f p).Allowed r.station w.a q s)
    (U : UFrame I) (le : U.f ≤ q) :
    ∃ u v,
      let t := { r.station with s0 := u, v0 := v }
      t.Valid U w.a ∧ Duration.Flexible t w.a U s.W (time r.station s.T) := by
  obtain ⟨d,g⟩ := h U le
  have k := pays.mono _ _ _ le
  refine ⟨d.s,d.v,g.station,?_⟩
  rcases k.long with e|e
  · exact (long (r.atShift d).station w.a _ _ e).flexible g.station (.of_forall k.positive)
  exact ⟨e.pos.mono (fun i p b _ => div_pos p (by positivity)), e.ratio⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
