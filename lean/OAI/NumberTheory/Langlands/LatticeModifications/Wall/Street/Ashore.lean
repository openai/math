module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Shore

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {F : FieldOver R.toGround} {D : ℝ}
    {c : S.Center} {C : Scene S F} {t : Tag R.p F.K}

abbrev salt (c : S.Center) (D : ℝ) (x : C.Framed) : c.profile.VertexData (F.beach D) :=
  VertexData.map (F.ashore D) (x c.i).data

def Submerges (c : S.Center) (D : ℝ) (x : C.Framed) (g : Gauge R.n R.E (F.beach D)) :=
  Gauge.map (algebraMap _ (F.spume D)) g = Gauge.map (F.surge D) (x c.i).close

variable (ht : ∀ j, C.tag j = t) {x : C.Framed}
    (cl : Cleared c.a (F.ashore D t.α) (salt c D x))
include ht

open Coset

include cl in
lemma tube (pos : 0 < D) (w : x.pilot.badge.White) :
    x.strings ∈ c.tube C t ht D := by
  rw [c.tube_iff t ht D x pos, c.beachTest_iff t ht]
  have r : Route (F.surfTag t D) (salt c D x).input (c.raft D x) := c.route t ht D x
  exact ⟨w, (r.returns_iff (F.leg t D) (sand_inj _) (F.surf_val t D) c.a).mpr
    (cl.erased _ (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)))⟩

include cl in
lemma submerge (pos : 0 < D) (w : x.pilot.badge.White) : ∃ g, Submerges c D x g := by
  obtain ⟨l,y,e⟩ := (c.tube_piers t ht D pos _).mp (tube ht cl pos w)
  let v := Gauge.map (F.surge D) (x c.i).close
  have span (i) : Columns.span (F.beach D) (1 : Mat R.n (F.spume D)) =
      Columns.span (F.beach D) (v i) := by
    have h := congrFun (congrFun e (Fin.last _)) i
    rw [Center.piers, Center.piers, c.mint_last] at h
    change (silt _ (mk _ ((x c.i).latFrame (Fin.last _)))).sub i =
      Columns.span (F.beach D) (Gauge.map (F.surge D) (1 : Gauge R.n R.E F.Frame) i) at h
    rw [←(x c.i).mk_close, map_one] at h
    exact h.symm
  choose g hg using fun i => (Columns.span_eq_iff (sand_inj _)).mp (span i)
  exact ⟨g, funext fun i => (one_mul _).symm.trans (hg i)⟩

lemma washed (i : R.I) :
    (fun j => Units.map (F.surge D).toMonoidHom ((C.tags i).z j)) =
    fun _ => F.surfTag t D := by
  funext j
  have : (C.tags i).z j = t.z := by rw [←ht ⟨i,j⟩]; rfl
  rw [this]

lemma salt_lang :
    c.raft D x 0 * Gauge.map (algebraMap _ _) cl.tally = Gauge.map (F.surge D) (x c.i).close := by
  have h := congrArg (Gauge.map (F.surge D)) (x c.i).lang
  rw [map_mul, Tags.trip, VertexData.map_trip, washed ht] at h
  rw [cl.trip _ _ (F.surf_val t D), Center.raft, Tags.Framed.latFrame_zero]
  exact h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
