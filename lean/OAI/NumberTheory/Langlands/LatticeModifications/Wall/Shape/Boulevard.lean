module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Crosswind

/-!
# Open-cover consequences
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

class Boulevard : Prop where
  point (m : ℕ) [NeZero m] (s : Set (S.trim m).Pt) (hc : IsClosed s) (hn : s.Nonempty) :
    ∃ z : S.trim m (baseAlg R.k), ∃ p, point z p ∈ s
  overlook (x : S.FullMat (baseAlg R.k)) (m : ℕ) [NeZero m] : OpenImm (overlook x m)

/-- Raw over perfect local tests. -/
lemma bridge_local_surj (h : S.Fits m l) [PerfectRing A R.p]
    [IsLocalRing A] (y : S.trim m A) :
    ∃ x, (S.bridge h).app (jet l x) = y := by
  let p := core.proj R.p A
  obtain ⟨x,hx⟩ := track_surj h.pos y
  refine ⟨Matrices.map (WittVector.map (inv p).hom.toRingHom) x, ?_⟩
  rw [bridge_jet,← map_track,hx,← map_comp,IsIso.inv_hom_id,map_id]

variable [S.Boulevard]

lemma overlook_cover (m : ℕ) [NeZero m] (z : (S.trim m).Pt) :
    ∃ x : S.FullMat (baseAlg R.k), z ∈ Set.range (ptMap (overlook x m)) := by
  let U := ⋃ x : S.FullMat (baseAlg R.k), Set.range (ptMap (overlook x m))
  have op : IsOpen U := isOpen_iUnion fun x =>
    (Boulevard.overlook x m).isOpenMap.isOpen_range
  apply Set.mem_iUnion.mp
  by_contra hz
  obtain ⟨y,p,hp⟩ := Boulevard.point (S:=S) m Uᶜ op.isClosed_compl ⟨z,hz⟩
  have hl := S.fits_top (m:=m) (by exact_mod_cast NeZero.pos m)
  obtain ⟨x,rfl⟩ := S.bridge_local_surj hl y
  apply hp
  refine Set.mem_iUnion.mpr ⟨x,point ((S.lookout m).app ()) p,?_⟩
  rw [ptMap_point,bridge_jet]
  change point ((S.trim _).map _ (S.track _ (finish (launch x _ * rise 0)
    (tune ((R.still m).app ()))))) p = _
  rw [launch_base,rise_zero,mul_one,tune_still,finish_one]

lemma bridge_zar {m : ℕ} (h : S.Fits m l) : ZarSurj (S.bridge h) := by
  have : NeZero m := ⟨(show 0 < m by exact_mod_cast h.pos).ne'⟩
  intro A y p
  obtain ⟨x,hx⟩ := S.overlook_cover m (point y p)
  apply ((Boulevard.overlook x m).near hx).mono
  rintro _ φ ⟨w,e⟩
  exact ⟨jet _ (foyer x w),(bridge_jet ..).trans e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
