module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Transcript
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.API

/-!
# Transcript by playbacks

Apply the duration bridge. Integrability and exact interpretation of
the finite physical arrays are independent of valid runs.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Duration _root_.MeasureTheory Filter

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
    {p : Nat.Primes} [(B.prime p).Central]
    {f : Festival B P R}
    {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type} {r : Station I l y}
    {A : Badges} {U : UFrame I} {s : Span I}

/-- Relay at any tier rule subordinate to the allowed poses. -/
public lemma relay_studio
    [Complete B.R]
    (hs : (studio S f p).Allowed r A U.f s)
    (bridge : Bridge f r A U)
    (enc : Encore (B.prime p))
    {tier : ℕ → Set (ArrayPose (r.poses A))}
    (mono : Monotone tier)
    (sub : ∀ n, tier n ⊆ {x | r.Allows A n x.1 x.2}) :
    ∃ v, Relay (⟨r, A, ⊤, v, tier, mono⟩ : Program (f.fleet p) U l y)
      ((studio S f p).sample r A tier s)
      (enc.perform f) := by
  let v : Viewport U := ⟨fun _ => 1, fun _ => zero_lt_one, s.W, hs.positive,
    fun H => by simpa only [one_mul] using hs.grows.eventually (eventually_ge_atTop H)⟩
  refine ⟨v, ?_, rfl, ?_, ?_, fun _ => rfl, rfl, ?_, ?_⟩
  · exact inferInstanceAs (IsProbabilityMeasure (B.prime p).law)

  · funext i
    simp only [Program.mass, Reserve.top_mass]
    rfl
  · funext i
    simp only [Program.unit, Reserve.top_unit]
    rfl
  · intro a ε he
    have ha : a.val ∈ arrays f r A U := by
      obtain ⟨n,k,h⟩ := a.property
      simp only [Program.mass, Program.unit, Reserve.top_mass, Reserve.top_unit] at h
      exact ⟨n,k,h.mono fun _ hi => ⟨fun _ hx => sub n (hi.1 _ hx),hi.2⟩⟩
    have lng : Flexible r A U v.W (time r s.T) := by
      rcases hs.long with h|h
      · exact (long r A s.W s.T h).flexible bridge.valid (.of_forall hs.positive)
      exact ⟨h.pos.mono (fun i p b _ => div_pos p (by positivity)), h.ratio⟩
    filter_upwards [bridge.compareFlexible v (fun _ => rfl) lng ha ε he] with i cmp b w pos le h
    refine ⟨?_,fun e => ?_⟩
    · change Integrable (length f r A (time r s.T) b a.val i) (B.prime p).law
      exact (length_continuous ..).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · have c := cmp b w pos le h (enc.seat e)
      erw [enc.agrees] at c
      exact c
  · intro b c _ _ u hu a
    exact .of_forall fun i => funext fun e => excess_eq f r A (time r s.T) b c hu a.val i e

public theorem take_transcript [Complete B.R]
    (allBridge : ∀ {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
      {r : Station I l y} {A}, r.Valid U A → Bridge f r A U)
    (enc : Encore (B.prime p)) (w : Word l) :
    Transcript (f.fleet p) (studio S f p) w := by
  intro a
  obtain ⟨v,h⟩ := relay_studio a.allowed (allBridge a.valid.station) enc
    (a.b.tier_mono ..) (fun _ _ h => h.1)
  exact ⟨v, _, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
