module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.LevelMap

/-!
# Criterion for persistence

Representation of new levels after strong extension is settled by
descending the level witness back down, keeping countably many old
levels fixed. Here we reduce persistence to this descent.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith Filter

variable {B B' : Base} (T : Tower B) (m : Map B.R B'.R)

/-- New levels can be descended to the base. Their joint motion with
each of the given countably many old levels already occurs there. -/
@[expose] def Descends (q : ℕ → LieQuotient T.K) : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (d' : PrimeMotion B'.P G), d'.IsLevel →
  ∃ d : PrimeMotion B.P G, d.IsLevel ∧
    ∀ i, ∀ᶠ p in cosparse, ∀ e', ∃ e,
      d.alpha p e = d'.alpha p e' ∧
      (T.motion (q i)).alpha p e = ((T.map B' m).motion (q i)).alpha p e'

variable {T m}

theorem valid_of_descends [T.Valid]
    (hg : ∀ F, (B.artin F).extend m B'.P = B'.artin F)
    (hl : ∀ q, ((T.map B' m).motion q).IsLevel)
    {q : ℕ → LieQuotient T.K} (hq : ∀ r, ∃ i, r ≤ q i)
    (hd : T.Descends m q) :
    (T.map B' m).Valid where
  level := hl
  retained_cofinite := Valid.retained_cofinite (T := T)
  transition h := (Valid.transition (T := T) h).extend m _
  gal := galCompatible_iff _ |>.mpr fun F => by
    rw [← hg]
    exact (T.proj_artin F).extend B' m
  exists_proj d' hd' := by
    obtain ⟨d, ld, hm⟩ := hd d' hd'
    obtain ⟨_, r, u, hu, _⟩ := Valid.exists_proj (T := T) d ld
    obtain ⟨i, hi⟩ := hq r
    have hv := hu.comp (Valid.transition hi)
    refine ⟨_, q i, _, ⟨hv.toTimePreserving, ?_⟩, rfl⟩
    filter_upwards [hv.event, hm i] with p hp hp' e'
    obtain ⟨e, he, he'⟩ := hp' e'
    rw [← he', ← he]
    exact hp e

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
