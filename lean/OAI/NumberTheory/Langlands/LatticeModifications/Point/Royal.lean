module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Livery
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Stride


/-!
# Single-player data for the enlarged-word argument

Geometry at the era index `I` (often the mission log); before the lag
the shared arithmetic stock only needs badge and color labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Terrain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type}

/-- Fixed through all choices of enlargement. -/
structure Study (l : S.Scope p) (I : Type) where
  U : UFrame I
  ci : U.CI
  x : Badge → Chip
  k : I → MicroLens
  j : ℕ
  y : ℕ → S.QuakeShape
  f : Face
  T : I → Terrain l y
  t : Terrain l y
  blotter : Fleck (fun i => (T i).venue) j
  u : ℝ
  pos : 0 < u
  slots : f.slots = {j}
  ordinary : (y j).Ordinary
  climate : Climate U f T t
  fits : Fits f t
  side (c : Col) : c.1 = j → t.side c = false
  sideT (i) (c : Col) : c.1 = j → (T i).side c = false
  native : S.clock.Native p ((y j).order false) blotter.blot.w
  root : l.RootDay (y j)
  light : blotter.FirstLight U root

attribute [instance] Study.ci

/-- Enlargement (and slot-stock for the pricing and safety arguments). -/
structure Dress extends Livery where
  a : Badge
  wide : Badge
  a_keep : a ∈ keep
  wide_keep : wide ∈ keep
  wide_width : wide.q = W

namespace Study

variable (s : Study l I) (D : Dress)

abbrev shape := s.y s.j
abbrev q (i : I) := (s.T i).venue.quake s.j
abbrev blot := s.blotter.blot
abbrev r := landX s.T s.t s.x s.k

abbrev sites := s.r.poses D.hull
abbrev m (i : I) := s.r.micro i D.a

/-- Keeping rational bookkeeping in the costume: stock (price badges)
uses literal badge chips. Other badges may have different actual chip widths
and exponents; total widths per color match as expressed via `dab`. -/
structure Wears : Prop where
  face : D.f = s.f
  wide (i) : s.r.micro i D.wide = s.m D i
  valid : s.r.Valid s.U D.hull
  fastest : FastestChip s.U D.hull s.r.x (fun b i => s.r.micro i b) D.a
  uniform (i) : D.take.Uniform (s.k i) (s.m D i)
  price (b) : b ∈ D.price → s.x b = b.chip
  wide_chip : s.x D.wide = D.wide.chip
  dab_top (σ : Schedule S.clock) :
    σ.dab s.x ⊤ D.hull = σ.dab Badge.chip ⊤ D.hull
  dab_reserve (σ : Schedule S.clock) :
    σ.dab s.x D.reserve D.hull = σ.dab Badge.chip D.reserve D.hull

lemma sigma : s.t.sched.sigma D.hull = 1 := by
  simp [Schedule.sigma,Schedule.weight,Schedule.vol,ClockData.vol]

namespace Wears

variable {s D} (h : s.Wears D)
include h

lemma hull : D.hull.slots = {s.j} := by rw [D.hull_slots,h.face,s.slots]

def slot : D.hull.slots := ⟨s.j, by rw [h.hull]; simp⟩

lemma fit : Fits D.hull.face s.t := by rw [D.hull_face,h.face]; exact s.fits

open Finset

lemma atSlot {j} (hj : j ∈ D.hull.slots) : D.hull.atSlot j = D.hull := by
  ext b
  refine Badges.mem_atSlot.trans (and_iff_left_of_imp fun hb => ?_)
  have g : b.slot ∈ D.hull.slots := mem_image_of_mem _ hb
  rw [h.hull,mem_singleton] at g hj
  exact g.trans hj.symm

lemma wage : s.r.s0.wage s.r.x ⊤ D.hull = s.t.sched.harvest D.hull := by
  rw [← s.t.wage]
  change s.t.sched.wage s.x .. = _
  simp only [Schedule.wage,h.hull,prod_singleton,
    h.atSlot (j := s.j) (by rw [h.hull]; simp),h.dab_top]

lemma live : s.r.Live s.U D.reserve D.hull := by
  intro j hj b hb
  rw [h.atSlot hj] at hb
  rw [hb.unique h.fastest,Livery.reserve,
    ite_eq_right (disjoint_left.mp D.disjoint D.a_keep)]
  exact fun n => ⟨n,le_rfl,rfl⟩

end Wears

abbrev regular (z : I → Badge → ℕ) : Study l I :=
  { s with x := Badge.chip, k := fun i => lens (z i) }

lemma wears_regular (z : I → Badge → ℕ) {D : Dress}
    (face : D.f = s.f) (sky : D.Sky s.U z D.keep D.a)
    (wide : ∀ i, zoomMicro (z i D.wide) = zoomMicro (z i D.a)) :
    (s.regular z).Wears D where
  face := face
  wide := wide
  valid := s.climate.valid ⟨by rw [D.hull_face,face],sky.rocket.flight⟩
  fastest := sky.rocket.fast
  uniform := sky.uniform
  price _ _ := rfl
  wide_chip := rfl
  dab_top _ := rfl
  dab_reserve _ := rfl

end Study
end OAI.NumberTheory.Langlands.LatticeModifications.Point
