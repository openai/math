module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Drapes

/-!
# Drops: simultaneous thinning

Slim inventory requested even on both sides.
Examples: thin the Y inventory arbitrarily retaining its hub,
with X inventory untouched (`Ribbon.drop`);
two slim inventories which are copies (color-matched);
the two hubs alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Slam

set_option autoImplicit false

open Supply Moray Stereo
open ArithmeticShtukas Choreo

variable {k : Type} [Field k] [NumberField k]
  {S : FieldSetup k} {p : Nat.Primes} {l : S.Scope p}
  {s : Slate S} {g : Rise l Unit}

/-- Pick smaller inventories on both sides, retaining both hubs. -/
structure Fold (s : Slate S) where
  G : Face
  F : Face
  subG : G ⊆ s.G 0
  pinG : (s.hub 0).val ∈ G
  subF : F ⊆ s.G 1
  pinF : (s.hub 1).val ∈ F

namespace Fold

variable (d : Fold s)

abbrev pair : Twin := ⟨0, 1, d.G, d.F⟩

abbrev tune (e : Event s g) : Tune l (g.y ()) :=
  { e.θ with pair := d.pair, left := ⟨_, d.pinG⟩, right := ⟨_, d.pinF⟩ }

lemma region : d.pair.face ⊆ s.pair.face :=
  Finset.union_subset_union d.subG d.subF

end Fold

/-- A fold retaining enough inventory compatibility (`Rainbow`). -/
structure Drop (s : Slate S) extends Fold s where
  lit : ∀ {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
    (e : Event s g) {D}, e.Safe D → Sponge.Rainbow (s.t g) (toFold.tune e)

/-- Any ribbon, including the broad ribbon. -/
abbrev Ribbon.drop (r : Ribbon s) : Drop s where
  toFold := ⟨_, _, r.sub, r.pin, le_rfl, (s.hub 1).property⟩
  lit _ _ safe := safe.drapes r

/-- Two isomorphic subinventories.
The proof obligation is conditional just so we don't have to
assume polish when specifying the request. -/
abbrev Fold.like (d : Fold s) (like :
    ∀ {a n}, Polished s a n → ∃ ε : d.G ≃ d.F, ∀ i : d.G, s.X i = s.X (ε i)) : Drop s where
  toFold := d
  lit _ _ safe :=
    let ⟨_, h⟩ := like safe.slate
    Sponge.Rainbow.of_equiv _ (fun _ => rfl) h

/-- Both inventories thinned right down to the hubs. -/
abbrev Slate.dot (s : Slate S) : Drop s :=
  Fold.like
    ⟨{(s.hub 0).val}, {(s.hub 1).val},
      Finset.singleton_subset_iff.mpr (s.hub 0).property, Finset.mem_singleton_self _,
      Finset.singleton_subset_iff.mpr (s.hub 1).property, Finset.mem_singleton_self _⟩
    (by
      intro a n h
      let c (j) : Face := {(s.hub j).val}
      let hub (j) : Unique (c j) :=
        ⟨⟨⟨_, Finset.mem_singleton_self _⟩⟩, fun i => Subtype.ext (Finset.mem_singleton.mp i.property)⟩
      let ε : c 0 ≃ c 1 := Equiv.ofUnique _ _
      have atHub (j) (i : c j) : s.X i = s.z := by
        rw [Finset.mem_singleton.mp i.property]
        exact h.color j
      exact ⟨ε, fun i => (atHub 0 i).trans (atHub 1 _).symm⟩)

private theorem Polished.across {a n} (h : Polished s a n) :
    ∃ ε : s.G 0 ≃ s.G 1, ε (s.hub 0) = s.hub 1 ∧
      ∀ i : s.G 0, s.X i = s.X (ε i) := by
  obtain ⟨u, same⟩ := h.twin 0 1
  refine ⟨u.trans (Equiv.swap (u (s.hub 0)) (s.hub 1)), by simp, fun i => ?_⟩
  have eq : s.X (u (s.hub 0)) = s.X (s.hub 1) := by rw [← same, h.color, h.color]
  rw [same, Equiv.trans_apply]
  by_cases hi : u i = u (s.hub 0)
  · rw [hi, Equiv.swap_apply_left, eq]
  by_cases hi' : u i = s.hub 1
  · rw [hi', Equiv.swap_apply_right, eq]
  rw [Equiv.swap_apply_of_ne_of_ne hi hi']

/-- Matching the inventories. E.g., first use pins of an actual palette on
the left, then request matching pins on the right. -/
theorem Ribbon.echo {a n} (r : Ribbon s) (h : Polished s a n) :
    ∃ d : Drop s, d.G = r.G ∧
      ∃ ε : r.G ≃ d.F, ε r.hub = ⟨_, d.pinF⟩ ∧
        ∀ i : r.G, s.X i = s.X (ε i) := by
  obtain ⟨u, u_hub, same⟩ := h.across
  let map (i : r.G) := u ⟨_, r.sub i.property⟩
  let F : Face := Finset.univ.image fun i => (map i).val
  have sub : F ⊆ s.G 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (map j).property
  have pin : (s.hub 1).val ∈ F :=
    Finset.mem_image.mpr ⟨r.hub, Finset.mem_univ _, congrArg Subtype.val u_hub⟩
  let v (i : r.G) : F := ⟨map i, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have bij : Function.Bijective v := by
    constructor
    · intro i j e
      have : map i = map j := Subtype.ext (congrArg (fun x : F => x.val) e)
      exact Subtype.ext (congrArg (fun x : s.G 0 => x.val) (u.injective this))
    · intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩
  let ε := Equiv.ofBijective v bij
  let d : Fold s := ⟨_, _, r.sub, r.pin, sub, pin⟩
  have matched (i : r.G) : s.X i = s.X (ε i) := same ⟨_, r.sub i.property⟩
  exact ⟨d.like (fun _ => ⟨ε, matched⟩), rfl, ε,
    Subtype.ext (congrArg (fun x : s.G 1 => x.val) u_hub), matched⟩

namespace Event
variable (e : Event s g) (d : Drop s)

abbrev play := d.tune e

abbrev room (salon : Salon g) (a : ℚ) : Plaza.Vineyard g :=
  { e.site salon a with θ := e.play d }

variable {e} {D : Daylight S}

lemma Safe.play_sky (ok : e.Safe D) (d : Drop s) (f) (sub : d.pair.face ⊆ f) :
    (e.play d).Sky D (⟨pure ()⟩ : UFrame Unit) f (fun _ => s.t g) (s.t g) :=
  have h := ok.sky _ le_rfl
  have fit := ok.slate.fit ok.cusp f
  have G := (ok.slate.cove ok.cusp 0).mono d.subG ⟨_, d.pinG⟩
  have F := (ok.slate.cove ok.cusp 1).mono d.subF ⟨_, d.pinF⟩
  { h with
    pair := ⟨ok.slate.pair.1, G.slots, F.slots⟩
    sub, fit
    climate := fit.legal.climate (.of_forall fun _ => rfl)
    fits := .of_forall fun _ => fit
    mild := fun _ hi => h.mild _ (d.region hi) }

end Event
end Slam

end OAI.NumberTheory.Langlands.LatticeModifications
