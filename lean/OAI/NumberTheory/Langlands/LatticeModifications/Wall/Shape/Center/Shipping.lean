module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos

/-! # Steady weather to fair -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open GD Pennon

variable {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T} {B : Cloak M n}
    {ι : Type} [Finite ι] {A : R.Alg}

namespace Pharos
variable {c : S.Center} {h : S.Fits 1 l} {I : B.Hinge}
    (g : c.Pharos h I ι)

abbrev coords (c : S.Center) (h : S.Fits 1 l) := S.run h ≫ c.landing

include g in
lemma hits [PerfectRing A R.p] (x : S.atlas l A) :
    c.a.Hits ((coords c h).app x) ↔ g.f.eval x = 0 := by
  rw [c.a.hits_iff_heading]
  exact (g.r.zero x).symm

variable [Grass.API] (w : c.Breeze)
abbrev jib := (g.strict w).beam ≫ Pennon.pull _ c.landing

lemma steady : (c.a.steady R.p R.k).Fair (g.jib w) := by
  suffices f : ∀ x, ptMap (g.jib w) x ∈ c.a.sound R.p R.k from
    fun {_} _ _ _ _ y => (c.a.fits_sound ((g.jib w).app y)).mp (by rw [← ptMap_point];exact f _)
  intro x
  have hx : x ∈ (fee B).afterglow := B.strict x
  rw [(fee B).afterglow_eq] at hx
  refine closure_minimal ?_ ((c.a.sound_closed ..).preimage (continuous_ptMap (g.jib w))) hx
  intro z hz
  obtain ⟨_,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect R.p z
  rw [Set.mem_preimage,ptMap_point,c.a.fits_sound]
  refine ⟨⟨_,g.paid w y⟩,fun h => False.elim ?_⟩
  rw [c.a.hits_iff_heading] at h
  apply ((fee B).ticket.nonvanishing_field y).mp hz
  exact ((g.strict w).split y).injective (((g.paid w y).trans h).trans (map_zero _).symm)


include w in
lemma low {K : Type} [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
    (x : S.atlas l (CommAlgCat.of R.k K)) (hx : g.f.eval x = 0) (u : ι → K) :
    c.a.Low ((coords c h).app x) (g.r.put.app x u) := by
  obtain ⟨y,t,rfl,rfl⟩ := g.z.sample x hx u
  exact (g.steady w y).2 ((g.hits _).mpr hx) _ ⟨t,rfl⟩

abbrev kite := (g.bubble w).beam ≫ Pennon.pull (c.a.sky ..) (S.seat 1 ≫ c.landing)

lemma clear : (c.a.clearSky R.p R.k).Fair (g.kite w) := by
  intro _ _ _ _ _ y
  have hz : g.f.eval (B.Q.map.app y) = 0 := by rw [← g.z.base];exact g.z.zero _ _
  refine ⟨(g.hits _).mpr hz,?_⟩
  rintro _ ⟨u,rfl⟩
  exact g.low w _ hz (g.z.d.east.app (B.q.app y) u)



end Pharos

/-- Perfectness and topology on stages sufficient for boarding. -/
structure Pilot (I : B.Hinge) : Prop where
  s : Zariski B.S.space ∧ PerfectLocal R.p B.S.space
  sa : Zariski B.S.gd.arr ∧ PerfectLocal R.p B.S.gd.arr
  q : Zariski B.Q.space ∧ PerfectLocal R.p B.Q.space
  qa : Zariski B.Q.gd.arr ∧ PerfectLocal R.p B.Q.gd.arr
  c : Zariski I.C ∧ PerfectLocal R.p I.C


namespace Pharos
variable {c : S.Center} {h : S.Fits 1 l} {I : B.Hinge}
    (g : c.Pharos h I ι)

def manifest [Grass.API] (w : c.Breeze) (t : Pilot I) : Manifest w h B where
  okS := t.s
  okSa := t.sa
  okQ := t.q
  okQa := t.qa
  strict := g.strict w
  paid _ := g.paid w
  steady := g.steady w
  bubble := g.bubble w
  clear := g.clear w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos
