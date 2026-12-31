module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps

/-!
# Closedness of the raw-read condition

Values at each broad width are in a ranked metric space.
Convergence of reads there implies convergence at every broad width,
and the result is still a read.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter Topology
open scoped RankMetric

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {C : R.Bundle} {F : Profile K.G} {v w : ℝ}
variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem continuous_rad (S : Seat R K) (C : R.Bundle) (q : Nat.Primes) (v w : ℝ) :
    Continuous (S.rad C q v w) :=
  (S.radixG C q v w).continuous_pull

theorem split_of_tendsto {x : S.Ecut C w} {u : ι → S.Ecut C w}
    (hu : ∀ᶠ i in l, S.Split C F w (u i)) (hx : Tendsto u l (𝓝 x)) :
    S.Split C F w x :=
  fun _ hs => tendsto_nhds_unique_of_eventuallyEq
    ((hx.inf_nhds tendsto_const_nhds).sup_nhds (hx.inf_nhds tendsto_const_nhds)) hx
    (hu.mono fun _ h => h _ hs)

theorem read_of_tendsto {x : S.Ink C} {u : ι → S.Ink C}
    (hu : ∀ᶠ i in l, S.Read C F (u i))
    (hx : ∀ {w}, F.mass < w → Tendsto (fun i => u i w) l (𝓝 (x w))) :
    S.Read C F x where
  le_slot hw := le_of_tendsto (hx hw) (hu.mono fun _ h => h.le_slot hw)
  rad hq hv k := tendsto_nhds_unique_of_eventuallyEq
    (((S.continuous_rad ..).tendsto _).comp (hx (hv.trans_le k))) (hx hv)
    (hu.mono fun _ h => h.rad hq hv k)
  split hw := split_of_tendsto (hu.mono fun _ h => h.split hw) (hx hw)

theorem normal_of_tendsto {x : S.Ink C} {u : ι → S.Ink C}
    (hu : ∀ᶠ i in l, S.Normal C F (u i))
    (hx : ∀ w, Tendsto (fun i => u i w) l (𝓝 (x w))) :
    S.Normal C F x where
  read := read_of_tendsto (hu.mono fun _ h => h.read) (fun _ => hx _)
  bot hw := tendsto_nhds_unique_of_eventuallyEq (hx _) tendsto_const_nhds
    (hu.mono fun _ h => h.bot hw)

namespace Generic

variable (g : S.Generic)
include g

theorem dist_rad {x y : S.Ecut C w} {q} (hq : q ∈ S.t.uses)
    (hv : F.mass ≤ v) (k : v ≤ w)
    (hx : x ≤ S.slot C w F) (hy : y ≤ S.slot C w F) :
    dist (S.rad C q v w x) (S.rad C q v w y) = dist x y := by
  simp only [dist_eq_rdist, rdist_eq]
  rw [← rad_sup, ← g.rad_inf hq hv k hx hy, g.rk_rad _ hq hv k (sup_le hx hy),
    g.rk_rad _ hq hv k (inf_le_left.trans hx)]

theorem dist_read {x y} (hx : S.Read C F x) (hy : S.Read C F y)
    (hv : F.mass < v) (hw : F.mass < w) :
    dist (x v) (y v) = dist (x w) (y w) := by
  obtain ⟨_, hq⟩ := g.usable
  wlog k : v ≤ w generalizing v w
  · exact (this hw hv (le_of_not_ge k)).symm
  rw [← hx.rad hq hv k, ← hy.rad hq hv k]
  exact g.dist_rad hq hv.le k (hx.le_slot hw) (hy.le_slot hw)

theorem tends_read {u : ι → S.Ink C}
    (hu : ∀ᶠ i in l, S.Read C F (u i))
    (hv : F.mass < v) {z : S.Ecut C v}
    (hz : Tendsto (fun i => u i v) l (𝓝 z))
    (hw : F.mass < w) : ∃ y, Tendsto (fun i => u i w) l (𝓝 y) := by
  obtain ⟨q,hq⟩ := g.usable
  rcases le_total w v with k | k
  · exact ⟨_, (((S.continuous_rad C q w v).tendsto _).comp hz).congr'
      (hu.mono fun _ h => h.rad hq hw k)⟩
  · obtain ⟨y, hy, rfl⟩ := g.rad_onto C hq hv.le k
      (le_of_tendsto hz (hu.mono fun _ h => h.le_slot hv))
    refine ⟨y, tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp hz).congr' (hu.mono fun i h => ?_))⟩
    exact (congrArg (dist · _) (h.rad hq hv k).symm).trans
      (g.dist_rad hq hv.le k (h.le_slot hw) hy)

theorem normal_closed {u : ι → S.Ink C}
    (hu : ∀ᶠ i in l, S.Normal C F (u i))
    (hv : F.mass < v) {z : S.Ecut C v} (hz : Tendsto (fun i => u i v) l (𝓝 z)) :
    ∃ x, S.Normal C F x ∧ x v = z ∧ ∀ w, Tendsto (fun i => u i w) l (𝓝 (x w)) := by
  have h (w) : ∃ y, Tendsto (fun i => u i w) l (𝓝 y) := by
    rcases le_or_gt w F.mass with hw | hw
    · exact ⟨_, tendsto_const_nhds.congr' (hu.mono fun _ a => (a.bot hw).symm)⟩
    · exact g.tends_read (hu.mono fun _ a => a.read) hv hz hw
  choose x hx using h
  exact ⟨x, normal_of_tendsto hu hx, tendsto_nhds_unique (hx v) hz, hx⟩

theorem normal_tendsto {u : ι → S.Ink C}
    (hu : ∀ᶠ i in l, S.Normal C F (u i))
    (hv : F.mass < v) {x} (hx : S.Normal C F x)
    (h : Tendsto (fun i => u i v) l (𝓝 (x v))) (w) :
    Tendsto (fun i => u i w) l (𝓝 (x w)) := by
  obtain ⟨y,hy,e,h⟩ := g.normal_closed hu hv h
  rw [← (g.normal_eq hy hx hv).mp e]
  exact h _

end Generic
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
