module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceGeo
public import OAI.NumberTheory.Langlands.BlochKato.Price.PullWidth
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpacePull

/-!
# Distances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

attribute [local simp] Set.insert_subset_iff
variable {k I J : Type} [NormedField k]

namespace Profile

theorem dist_comm (φ : Profile k I) (a b : I) : φ.dist a b = φ.dist b a := by
  rw [dist, dist, Finset.pair_comm]

theorem pull_dist (φ : Profile k I) (f : J → I) (a b : J) :
    (φ.pull f).dist a b = φ.dist (f a) (f b) := by
  simp [dist, pull_width]

theorem cut_dist (φ : Profile k I) {s : Set I} {a b} (ha : a ∈ s) (hb : b ∈ s) :
    (φ.cut s).dist a b = φ.dist a b :=
  cut_width _ (by simp [ha, hb])

namespace Geometry

variable {φ : Profile k I} {s : Set I} {a b c : I}

theorem dist_nonneg (h : φ.Geometry s) (ha : a ∈ s) (hb : b ∈ s) :
    0 ≤ φ.dist a b :=
  h.nonneg ⟨by simp, by simp [ha, hb]⟩

theorem dist_self (h : φ.Geometry s) (ha : a ∈ s) : φ.dist a a = 0 := by
  simpa [dist] using h.singleton ha

theorem triangle (h : φ.Geometry s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    φ.dist a c ≤ φ.dist a b + φ.dist b c := by
  have x : Active s {a, b} := ⟨by simp, by simp [ha, hb]⟩
  have y : Active s {b, c} := ⟨by simp, by simp [hb, hc]⟩
  refine le_trans ?_ (h.union x y ⟨b, by simp⟩)
  unfold dist
  exact h.mono ⟨by simp, by simp [ha, hc]⟩ ⟨by simp, by simp [ha, hb, hc]⟩ (by simp)

end Geometry

theorem Space.geo [IsUltrametricDist k] [GeoAPI] {φ : Profile k I} {s : Set I}
    (h : φ.Space s) : φ.Geometry s :=
  GeoAPI.geometry h

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Reading tuples
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I J L : Type} [NormedField k] [IsUltrametricDist k] [SpaceAPI]

namespace Profile.Space

variable {φ : Profile k I} {s : Set I}

theorem tuple [Nonempty J] (h : φ.Space s) {f : J → I} (hf : ∀ j, f j ∈ s) :
    (φ.pull f).Space Set.univ := by
  rw [← Profile.cut_univ (φ.pull f)]
  exact h.atlas.pull_cut (fun j _ => hf j) Set.univ_nonempty

theorem tuple_eq (h : φ.Space s) {f g : J → I}
    (hf : ∀ j, f j ∈ s) (hg : ∀ j, g j ∈ s)
    (eq : ∀ j, φ.dist (f j) (g j) = 0) :
    φ.pull f = φ.pull g := by
  rw [← Profile.cut_univ (φ.pull f), ← Profile.cut_univ (φ.pull g)]
  exact h.atlas.zero (fun j _ => hf j) (fun j _ => hg j) (fun j _ => eq j)

/-- Tuple in an induced face. -/
theorem tuple_face (h : φ.Space s) (f : J → I) {t : Set J} {g : L → J}
    (hg : ∀ l, g l ∈ t) :
    ((φ.pull f).cut t).pull g = φ.pull (f ∘ g) := by
  rw [Profile.face_pull _ hg, h.atlas.comp]

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
