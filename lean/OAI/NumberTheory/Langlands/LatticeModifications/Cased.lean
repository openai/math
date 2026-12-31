module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck

/-!
# Points belong to compact tiers

Poses on a point spot are in a uniform tier once the displacement
is strictly positive.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

theorem Blot.trace_level (b : Blot S) : ∃ n, b.trace ⊆ S.levels n := by
  have c : Continuous b.addr := by unfold Blot.addr; fun_prop
  obtain ⟨n,h⟩ := S.levels.exists_superset_of_isCompact (b.mask.property.compact.image c)
  exact ⟨n,(Set.image_mono subset_closure).trans h⟩

namespace FieldSetup.Scope.Quake

variable {q : l.Quake} {n : ℤ}

lemma Contact.stringBounded_iff {w t} {x y : q.String false} (h : q.Contact w t x y)
    (nw : S.clock.Native p (q.shape.order false) w) (ht : 0 < t) :
    x.Bounded n ↔ y.Bounded n :=
  Tags.String.Box.bounded_iff h ((((q.arr false).boxSpeed_fast p.2.pos nw).scale ht).toNative)

lemma Pair.alsoBounded (x : q.Pair)
    (h : (x.string false).Bounded n) (s) : (x.string s).Bounded n := by
  cases s
  · exact h
  · have k : ((x.string true).lat 0).Bounded n := by
      rw [← x.compat.2 0 0 (by simp)]
      exact Tags.String.bounded_iff_zero.mp h
    exact Tags.String.bounded_iff_zero.mpr k

end FieldSetup.Scope.Quake

namespace Fleck
variable {I J : Type*} {U : UFrame I} {v : I → Venue l y} {j : ℕ}

/-- The zone stays in a fixed compact tier. -/
def Cased (f : Fleck v j) (U : UFrame I) : Prop :=
  ∃ n, ∀ᶠ i in U.f, ∀ t > 0, ∀ z ∈ f.zone i t, z.Tier n

variable {f : Fleck v j}

lemma Cased.reindex (h : f.Cased U) {V : UFrame J} (r : V.Reindex U) :
    (f.reindex r).Cased V :=
  h.imp fun _ p => r.tendsto.eventually p

lemma FirstLight.cased {x} (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w) :
    f.Cased U := by
  obtain ⟨b,hb,hn⟩ := h.near
  obtain ⟨m,hm⟩ := x.exists_bounded
  obtain ⟨n,hlev⟩ := f.blot.trace_level
  refine ⟨max m.toNat n, ?_⟩
  filter_upwards [hn] with i hi
  obtain ⟨z,hz,s⟩ := hi
  intro t ht a ha
  rw [f.zone_of hz] at ha
  exact ⟨S.levels.subset (le_max_right ..) (hlev ha.2),
    a.alsoBounded ((ha.1.stringBounded_iff nw ht).mp
      ((s.bounded_iff hb).mp (hm.weaken (by omega))))⟩

end Fleck

namespace Station

variable {I : Type} {U : UFrame I} (r : Station I l y)
  {j : ℕ} {f : Fleck r.v j} {A : Badges}

lemma allows_spot (h : f.Cased U) (hj : A.slots = {j}) :
    ∃ n, ∀ᶠ i in U.f, ∀ t > 0, ∀ P ∈ r.spot A f i t, r.Allows A n i P := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  filter_upwards [hn] with i hi
  rintro t ht P ⟨⟨hx,z⟩, inside⟩
  refine ⟨?_,inside⟩
  rintro ⟨k,hk⟩
  obtain rfl : k = j := by simpa [hj] using hk
  exact hi t ht _ z

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
