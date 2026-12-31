module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color

/-!
# Local legends; finite covers of seasons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

namespace FieldSetup.Scope.Quake

/-- Eligibility of a single slot. -/
structure InSeason (q : l.Quake) : Prop where
  legal : q.Legal
  standard : q.Standard
  openQ : q.Open
  divided : q.Divided

end FieldSetup.Scope.Quake

variable {f : Face} {t : Terrain l y}

lemma Terrain.Fits.inSeason (h : Fits f t) (s) (hs : s ∈ f.slots) :
    (t.venue.quake s).InSeason :=
  ⟨h.legal.legal _ hs, h.legal.standard _ hs, h.openQ _ hs,
   h.dividedQ _ hs⟩

lemma Terrain.NearFit.mem {D} (n : NearFit f t D) (h : Fits f t) : t ∈ D :=
  n (U := ⟨pure ()⟩) (T := fun _ => t) (.of_forall fun _ => h)
    (h.legal.climate (.of_forall fun _ => rfl))

namespace Legend.Patch

def Perennial (R : Patch l) : Prop :=
  ∀ {y f} {t : Terrain l y}, Terrain.Fits f t →
    ∀ Z, Z ⊆ f.slots → Z.Nonempty → ∃ (σ : Type) (L : Legend l y Z σ),
      L.Calm ∧ Terrain.NearFit f t {x | R.OpenAt L x.venue}

variable {R : Patch l} {D : Set (Terrain l y)}

lemma Perennial.near (p : R.Perennial) (h : Terrain.Fits f t) :
    ∃ D, R.Covers f D ∧ Terrain.NearFit f t D := by
  let A := {Z : Finset ℕ | Z ⊆ f.slots ∧ Z.Nonempty}
  have : Finite A := by
    refine Set.Finite.to_subtype (f.slots.powerset.finite_toSet.subset ?_)
    exact fun _ hz => Finset.mem_powerset.mpr hz.1
  choose σ L calm n using fun Z : A => p h Z Z.2.1 Z.2.2
  refine ⟨{x | ∀ Z : A, R.OpenAt (L Z) x.venue}, ?_, ?_⟩
  · intro Z hz z
    let a : A := ⟨Z,hz,z⟩
    exact ⟨Unit, inferInstance, fun _ => σ a, fun _ => L a,
      fun _ x => ⟨(), x a, calm a⟩⟩
  · intro _ _ _ e c
    exact eventually_all.mpr fun Z => n Z e c

private lemma extract {X : Type} (r : X → X → Prop)
    (h : ∀ {I : Type} (U : UFrame I) (T : I → X), ∃ x, ∀ᶠ i in U.f, r x (T i)) :
    ∃ s : Finset X, ∀ x, ∃ y ∈ s, r y x := by
  classical
  by_contra! b
  choose T g using b
  let U : UFrame (Finset X) := ⟨.of atTop⟩
  obtain ⟨x,e⟩ := h U T
  obtain ⟨i,z,w⟩ := (e.and (Ultrafilter.of_le atTop (eventually_ge_atTop ({x}:Finset X)))).exists
  exact g i x (w (Finset.mem_singleton_self _)) z

lemma Perennial.covers (p : R.Perennial) (b : Terrain.FitBelt f D) : R.Covers f D := by
  intro Z z z'
  choose σ L c n using fun x : D => p (b.fits x.2) Z z z'
  obtain ⟨s,h⟩ := extract (fun x (t : D) => R.OpenAt (L x) t.val.venue) (by
    intro I U T
    have e : ∀ᶠ i in U.f, (T i).val ∈ D := .of_forall fun _ => Subtype.property _
    obtain ⟨x,w,g⟩ := b.limit e
    exact ⟨⟨x,w⟩, n ⟨x,w⟩ (e.mono fun _ => b.fits) g⟩)
  refine ⟨s, inferInstance, fun i => σ i, fun i => L i, ?_⟩
  intro t w
  obtain ⟨x,m,e⟩ := h ⟨t,w⟩
  exact ⟨⟨x,m⟩, e, c x⟩

end Legend.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
