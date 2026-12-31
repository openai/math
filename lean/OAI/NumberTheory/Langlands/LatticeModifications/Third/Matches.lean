module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartBoxes
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Snap

/-!
# Matching with the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

open Filter

variable {y : ℕ → S.QuakeShape} {I : Type} {r : Station I l y} {A : Badges} {q : Filter I}

theorem matches_of_tags (leg : ∀ z ∈ A.slots, (r.v0.quake z).Legal)
    (lim : ∀ z ∈ A.slots, ∀ j d,
      ∀ᶠ i in q, ((r.v i).tag z j).α - (r.v0.tag z j).α ∈ Tags.integralDepth p _ d) :
    Matches r A q := by
  intro z d
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let U : UFrame I := ⟨u⟩
  have lU : Venue.Limit U A.slots r.v r.v0 :=
    fun k hk j e => (lim k hk j e).filter_mono hu
  have ts : ∀ᶠ i in U.f, TagSynch d ((r.v i).tag z) (r.v0.tag z) :=
    eventually_all.mpr fun j => lU z z.2 j d
  change ∀ᶠ i in U.f, _
  filter_upwards [ts, Campaign.image_limit lU leg d] with i sync compare
  refine ⟨sync.symm, fun x => ?_⟩
  obtain ⟨y', hy⟩ := compare x
  exact ⟨_, hy z⟩

lemma valid_matches {U : UFrame I} (h : r.Valid U A) :
    Matches r A U.f :=
  matches_of_tags h.legal h.v

end OAI.NumberTheory.Langlands.LatticeModifications.Third
