module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album

/-!
# Compression into literal marked plaques

A variant of `PressureRoots.postcards` using third charts;
also gives an exact compression on the whole tier, charging
the image to another fixed tier. Thus we can use the usual
reframing invariance for pressure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

open PressureRoots MGL

namespace AnchorCharts

def Compression (l : S.Scope p) : Prop :=
  ∀ n : ℕ, ∃ (x : Album l) (m : ℕ), IsCompact x.pictures ∧
    ∀ {I : Type} {y} {A} (r : Station I l y) (P : AnchorCharts l y A), P.Valid r.v0 →
      ∀ (i : I) (u : r.poses A i), ⟨i, u⟩ ∈ P.tier r n → ∃ u' : r.poses A i,
        Reframe u u' ∧ (∀ z, (u'.pair z).label ∈ x.pictures) ∧
        ⟨i, u'⟩ ∈ P.tier r m

local instance : MulAction l.Jᵐᵒᵖ (AutoSpace S.n F) := l.action

-- Proof adapted from ../../PressureRoots/Album.lean
theorem compression_of_preserves
    [LocallyCompactSpace l.J] [SecondCountableTopology l.J]
    [T2Space (AutoSpace S.n F)] [BorelSpace (AutoSpace S.n F)]
    (ok : l.geometry.OK) (h : ∀ n, ∃ K, Preserves l n K) :
    Compression l := by
  intro n
  obtain ⟨K, hK⟩ := h n
  obtain ⟨x, rfl, ht⟩ := Album.cover ok K hK.co (S.levels.isCompact n)
  obtain ⟨N, hN⟩ := S.levels.exists_superset_of_isCompact (x.compact ok)
  refine ⟨x, max n N, x.compact ok, ?_⟩
  intro I y A r P hP i u hu
  have t : u.Tier n := hu.1.tier
  choose j hj w hw using fun z => x.compress ok (ht (t z).label)
  let u' : r.poses A i := ⟨fun z => (u.pair z).window (1, j z, w z), u.offset⟩
  refine ⟨u', ⟨fun z => ⟨j z, w z, rfl⟩, rfl⟩, hw, ⟨?_, hu.1.inside⟩, ?_⟩
  · intro z
    refine ⟨S.levels.subset (le_max_right _ _) (hN (hw z)), fun s => ?_⟩
    exact (hK.bound (x.K.inv_mem (hj z)) _ ((t z).bound s)).weaken
      (by exact_mod_cast le_max_left n N)
  · intro z
    obtain ⟨k, le, _, via, bound, anc⟩ := hu.2 z
    refine ⟨k, le.trans (le_max_left ..), AnchorChart.fits_mono (le_max_left ..) ?_⟩
    have m := x.K.inv_mem (hj z)
    exact ⟨_, (hP z k).shift via (j z)⁻¹, hK.bound m _ bound, hK.anchor m _ bound anc⟩

end AnchorCharts

end OAI.NumberTheory.Langlands.LatticeModifications.Third
