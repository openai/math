module

public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.LMS.Solar.CenterSolar
public import OAI.NumberTheory.Langlands.EN.Compass.CompassSolar
public import OAI.NumberTheory.Langlands.EN.Print
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
public import OAI.NumberTheory.Langlands.IsGeoLine.ParallelTest

/-! # Geometry of centered parallels to given anchors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Rail

open EN Lab

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {S T : LMS C} {F : SGFun K.groupoid (Row.core C)}
    {c : ∀ A, ℝ → S (F.row A)} (h : S.Rail F c)
    {d : ∀ A, ℝ → T (F.row A)} (k : T.Rail F d)
    {A : Lab K}
    [CenterAPI.{0}]

def compass : Compass (S.centerGeo F) where
  line A t := S.asCenter F (c A t) (h.centered A t)
  zero A := Subtype.ext (h.zero A)
  isLine A := h.line A
  push_line e t := Subtype.ext (h.push e t)
  tens_line A B t := Subtype.ext (h.mul A B t)
  control e he s t hst := Subtype.ext (h.control e he s t hst)

/-- Rail geometry. -/
def geo : Geo K := h.compass.geo

instance [S.Cone] : IsCone h.geo := inferInstanceAs (IsCone h.compass.geo)

theorem rate (A) : h.geo.rate A = dist (c A 1) 0 ^ 2 :=
  h.compass.rate_geo A

/-- Realize states as points of S. -/
def stamp : Print h.geo S F 1 where
  app x := S.unCenter F x.1
  dist_sq _ _ := (one_mul _).symm
  map_zero _ := rfl
  centered x := x.1.2
  map_push _ _ := rfl
  map_tens _ _ := rfl

@[simp] theorem dist_stamp (x y : State h.geo A) :
    dist (h.stamp x) (h.stamp y) = dist x y := rfl

@[simp] theorem stamp_anchor (A t) : h.stamp (anchor h.geo A t) = c A t :=
  congrArg (S.unCenter F) (h.compass.embed_anchor A t)

theorem line_stamp (A) : h.stamp.line A = c A :=
  funext (h.stamp_anchor A)

theorem stamp_warm (x : State h.geo A) (t) :
    h.stamp (warm x t) = slide (c A) (h.stamp x) t := by
  rw [h.stamp.map_warm,h.line_stamp]

theorem parallel_stamp (x : State h.geo A) : GeoParallel (c A) (h.stamp x) := by
  rw [← h.line_stamp]; exact h.stamp.parallel _

def state (x : S (F.row A)) (hc : S.Centered x) (hp : GeoParallel (c A) x) :
    State h.geo A :=
  ⟨S.asCenter F x hc,
   ((h.compass.isLine A).parallel_test _).mpr (((h.line A).parallel_test x).mp hp)⟩

@[simp] theorem stamp_state (x : S (F.row A)) (hc hp) : h.stamp (h.state x hc hp) = x := rfl

theorem range_stamp (A) :
    Set.range (h.stamp.app (A := A)) = {x | S.Centered x ∧ GeoParallel (c A) x} := by
  ext x
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨h.stamp.centered x,h.parallel_stamp x⟩,
    fun ⟨hc,hp⟩ => ⟨_,h.stamp_state x hc hp⟩⟩

def extract (x : S (F.row A)) : State h.geo A :=
  Classical.epsilon fun y => h.stamp y = x

@[simp] theorem extract_stamp (x : State h.geo A) : h.extract (h.stamp x) = x :=
  (h.stamp.inj ..).mp (Classical.epsilon_spec (p := fun y => h.stamp y = h.stamp x) ⟨x,rfl⟩)

theorem stamp_extract (x : S (F.row A)) (hc : S.Centered x) (hp : GeoParallel (c A) x) :
    h.stamp (h.extract x) = x := by
  obtain ⟨y,rfl⟩ := show x ∈ Set.range h.stamp.app from h.range_stamp A ▸ And.intro hc hp
  rw [extract_stamp]

theorem solar_maps (f : S.Solar T) (hfd : ∀ A t, f (c A t) = d A t) :
    h.compass.Maps k.compass (f.centerSolar F) :=
  fun A t => Subtype.ext (hfd A t)

def solar (f : S.Solar T) (hfd : ∀ A t, f (c A t) = d A t) : EN.Solar h.geo k.geo :=
  (h.solar_maps k f hfd).solar

theorem stamp_solar (f : S.Solar T) (hfd) (x : State h.geo A) :
    k.stamp (h.solar k f hfd x) = f (h.stamp x) := rfl

end OAI.NumberTheory.Langlands.LMS.Rail
