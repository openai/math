module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.API

/-!
# Playback as part of the pressure specification

For fidelity, it matters that we measure **the right conditions**.
In particular the waveforms must be the calibrated ones.
Lattices are built formally even without this qualification; we want
this too for the main result. See `Festival.Plays`, `Vibe.Taut`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Filter

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit}
  {R : RateAtlas K} [LengthComplete B.R.G] (f : Festival B T R)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

def TautPlayback (r : Station I l y) (A : Badges) (q : Filter I) : Prop :=
  ∀ n k : ℕ, ∀ᶠ i in q, ∀ X, r.Allows A n i X →
    ∀ (j : r.threads ⊤ A i),
      (∀ t, 0 ≤ t → f.Plays k (r.x j.1) (r.route ⊤ A i X j) t) ∧
      (∀ e, ((f.choir e).vibe f.tuner (r.route ⊤ A i X j)).Taut (r.x j.1))

def Backstage : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : FieldSetup F)
    (p : Nat.Primes) (l : S.Scope p) (w : Word l)
    (I : Type) (q : Filter I) (r : Run I w), r.Valid q →
      TautPlayback f r.station w.a q

lemma TautPlayback.of_ultra (r : Station I l y) (A : Badges) (q : Filter I)
    (h : ∀ U : UFrame I, U.f ≤ q → TautPlayback f r A U.f) :
    TautPlayback f r A q := by
  intro n k
  exact mem_iff_ultrafilter.mpr fun u hu => h ⟨u⟩ hu n k

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
