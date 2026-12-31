module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height

import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Compact bounds for sites, pairs and songs

Wrappers for trajectory height and kinematics.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

namespace Quake.Site

lemma offset_one (y : q.Site s) : y.offset 1 = y := by
  simp [offset]

lemma offset_mul (y : q.Site s) (g h : Offset S.n F) :
    y.offset (g*h) = (y.offset g).offset h := by
  simp [offset, mul_smul]

end Quake.Site

lemma Kinematics.site_sane (h : l.Kinematics) (y : q.Site s)
    {t} (ht : t ∈ closure {t | Ordered p q.shape s t}) (v b j) :
    (y.path (S.dial t v) b j).Sane :=
  h.sane y.realized (h.sorted ht v).toReady b j

lemma HeightLaws.site_bound (h : l.HeightLaws)
    (B : ℝ) (n : ℕ) {D} (hD : IsCompact D) :
    ∃ C > (0 : ℝ), ∀ {q : l.Quake} {s} (y : q.Site s),
      y.string.Bounded n → y.label ∈ D →
      ∀ {t : S.clock.Color}, ‖t‖ ≤ B → ∀ v b j,
        (y.path (S.dial t v) b j).Bounded C := by
  obtain ⟨C,hC,c⟩ := h.compact_bound B n hD
  refine ⟨C,hC,fun y hy hd => c y.realized ((y.plate_thick n).2 hy) ?_⟩
  change toAuto y.base ∈ D
  rwa [y.toAuto_base]

lemma tier_offset (l : S.Scope p) (n : ℕ) {K : Set (Offset S.n F)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {q : l.Quake} (y : q.Pair), y.Tier n → ∀ g ∈ K, (y.offset g).Tier N := by
  have h : Continuous fun x : Offset S.n F × AutoSpace S.n F => (Offset.adel x.1)⁻¹ • x.2 := by
    fun_prop
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact
    ((hK.prod (S.levels.isCompact n)).image h)
  refine ⟨max m n, fun y hy g hg => ⟨?_, (hy.mono (le_max_right m n)).bound⟩⟩
  exact S.levels.subset (le_max_left m n) (hm ⟨(g,y.label),⟨hg,hy.label⟩,rfl⟩)

lemma Kinematics.song_sane (h : l.Kinematics) (y : q.Site s)
    {t} (ht : t ∈ closure {t | Ordered p q.shape s t}) (m j r) :
    (y.songs t m j r).Sane :=
  h.site_sane y ht _ _ _

lemma HeightLaws.song_bound (h : l.HeightLaws) (B : ℝ) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ {q : l.Quake} (y : q.Pair), y.Tier n →
      ∀ {t : S.clock.Color}, ‖t‖ ≤ B → ∀ s m j r,
        ((y.site s).songs t m j r).Bounded C := by
  obtain ⟨C,hC,c⟩ := h.site_bound B n (S.levels.isCompact n)
  exact ⟨C,hC,fun y hy _ ht s _ _ _ => c (y.site s) (hy.bound s) hy.label ht _ _ _⟩

lemma Kinematics.offset_pair (h : l.Kinematics) (y : q.Site s)
    (g g' : Offset S.n F) (d b j) :
    ((y.offset g).path d b j).Fully ((y.offset g').path d b j) (S.move b (g'⁻¹*g)) := by
  have h' := h.offset (y.offset g) (g⁻¹ * g') d b j
  rw [← y.offset_mul, mul_inv_cancel_left, ← map_inv, mul_inv_rev, inv_inv] at h'
  exact h'

lemma Kinematics.song_offset (h : l.Kinematics) (y : q.Site s)
    (g g' : Offset S.n F) (t m j r) :
    ((y.offset g).songs t m j r).Fully ((y.offset g').songs t m j r)
      (S.move (S.chassis.summand m j r) (g'⁻¹*g)) :=
  h.offset_pair y g g' _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
