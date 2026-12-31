module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedSale
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-!
# Looking through the oriel

Viewer criterion for records. Suppose we can draw the paid roll through
a soft beam, and the restriction of that roll to the bare seeds agrees
with the picture on a compatible shining beam (covering the bare lab).
Then on a live pair **the bare record itself** under bare evaluation
matches the stroke of the paid relief edge. For this, the latter
should be an inlet (typically monic in the heart).

Proof: introduce the deferred beam; lamp rigidity with bare beam
yielding a commuting square; read off the assertion after metal
extension, and descend using the inlet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG _root_.CategoryTheory Lab Probe

-- Composite frame/trace unification
set_option backward.isDefEq.lazyProjDelta false

variable {ι σ : Type} {d : σ → ℕ}
variable {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {M : Metal} {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj}
variable {l : Light (A.sec m).C M d}
variable {j : A.seed.Map G} {w : A.seed.Obj} {v : G.Obj} {edge : G.edge v (j.obj w)}
variable {X : (A.sec m).C.Obj} {f : X ⟶ (A.gen m).obj w}


/-- Under the frame at w, f becomes b. -/
def Reads (x : Light.Frame l (R.pre j) (A.gen m)) (f : X ⟶ (A.gen m).obj w)
    {t} (hw : R.live (j.obj w) t) {Z} (b : Z ⟶ R.obj (j.obj w) t) :=
  Same ((Light.trace l t).map f ≫ (x.iso w t hw).hom) b

section
variable {D : DGCat.{0}} {F : (A.sec m).C ⟶ D} {k : Light D M d} {g : G.Rep D.Obj}
variable {i : (A.gen m).post F.h ≅ g.pre j}
variable {x : Light.Frame l (R.pre j) (A.gen m)} {y : Light.Frame k R g}

theorem reads_of_square (sq : LampSquare i x (y.fpre j))
    (h : Same (F.h.map f ≫ i.hom.app w) (g.map edge))
    {t} (hv : R.live v t) (hw : R.live (j.obj w) t) :
    Reads x f hw (R.stroke edge t) := by
  refine Same.trans ((Same.of_iso _ _ (sq.line t) f).symm.post (x.iso w t hw).hom) ?_
  erw [Category.assoc, sq.line_sq]
  change Same ((Light.trace k t).map (F.h.map f) ≫ _) _
  rw [← Category.assoc, ← Functor.map_comp]
  exact ((h.map _).post _).trans ⟨y.iso v t hv, y.naturality edge t hv hw⟩

end

/-- Descend reading through a unit metal extension. -/
theorem reads_of_post {N : Metal} {e : M.C ⟶ N.C}
    (de : e.Shows M.price N.price 1)
    {x : Light.Frame l (R.pre j) (A.gen m)}
    {t} (hw : R.live (j.obj w) t)
    {Z} {b : Z ⟶ R.obj (j.obj w) t}
    (hi : Inlet M.price (-1/2) b)
    (h : Reads (R := R.post e.h) (l := l.post (N := N) e) (x.fpost e) f hw (e.h.map b)) :
    Reads x f hw b := by
  refine hi.same (DMap.shows_one.mp de) ?_
  change Same (e.h.map ((Light.trace l t).map f ≫ (x.iso w t hw).hom)) (e.h.map b)
  rw [Functor.map_comp]
  refine ((Same.of_iso _ _ (Light.tracePost (N := N) l e t) f).symm.post
    (e.h.map (x.iso w t hw).hom)).trans ?_
  rw [Category.assoc]
  exact h


variable [Fintype σ] [SealLaw] [PackLaw] [PrismLaw] [ComparisonAPI]
variable {κ : Type} {K : Lab κ} {V : Venue K} {p : Route ι κ}
variable {s : Stencil σ ι} {s' : Stencil σ κ}

/-- Read-through criterion. The restriction of the paid roll should
be positive (this includes being readable high). -/
theorem Recover.reads {k : Light V.C M d} {r r' : ℝ}
    {g : G.Rep V.C.Obj}
    (h : Recover A m V p (g.pre j) w (g.map edge) f)
    (a : A.Ready) (lic : V.License L p)
    (c : s.Covers L) (u : ∀ z, s'.route z = p (s.route z))
    (m' : M.Good)
    (gl : Light.Shines l L s (A.sec m).P.price r)
    (gk : Light.Softly V k s' r')
    (drew : Light.Draws k R g)
    (pos : (M.portrait d).Positive (R.pre j))
    (x : Light.Frame l (R.pre j) (A.gen m))
    {t} (hv : R.live v t) (hw : R.live (j.obj w) t)
    (hi : Inlet M.price (-1/2) (R.stroke edge t)) :
    Reads x f hw (R.stroke edge t) := by
  obtain ⟨F,atF,i,e,ef⟩ := h
  have de := m'.shows_pack (U := UFrame.omega)
  let N := Metal.pack UFrame.omega (fun _ => M)
  refine reads_of_post (N := N) de hw hi ?_
  obtain ⟨y⟩ := gk.draws lic u m' c drew
  refine reads_of_square (i := i) (y := y) ?_ ⟨e,ef⟩ hv hw
  exact (a.lampSquare (Metal.pack_good (fun _ => m')) i (positive_post (N := N) pos de)
    _ _ c (gl.post (N := N) m' de)
    (((gk.defer lic u m').shines lic.staffed.bench).comp atF.shows)).some


end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
