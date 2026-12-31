module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Horizontal

/-!
# Access from a weak slope budget

The rent consumes just one horizontal class to make room for the unit peak.
Thus at any strict width we have access (positive lift modulo verticals),
interpolating with an infinitesimal width lift on the solid fort.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Supply Filter _root_.Topology AG

namespace Wall.Ordnance.PeakBody

/-- Paying for the unit peak from any price with large panel gaps. -/
structure Lift {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    (X : A.PeakBody f) : Prop where
  horiz {w} : S.ValidWidth w → X.farm.hrz w ∈ X.G.weak
  plus {w} : S.ValidWidth w → (∀ j, 2 ≤ f.speed j * S.widthGap w j) →
    X.farm.hrz w + X.P.xi ∈ X.G.weak

end Wall.Ordnance.PeakBody

structure Wall.RiseHeightAPI {R : Roster} (S : Shape R) : Prop where
  high : S.RankOne → ∃ n : ℕ, ∀ {A : Ordnance S} {f : Fan S}, n ≤ A.floor →
    ∀ X : A.PeakBody f, X.Dorsal → X.Lift

namespace Airspace

open LinearAlgebra.Langlands

open ClockData PeakWidth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {a : Airspace s} {r : PeakRent s}
variable {A : Ordnance a.shape} {X : A.PeakBody a.fan}

lemma gap_rows (a : Airspace s) (v j) :
    a.shape.widthGap (a.rows v) j = s.gap v (a.panel j) := by
  rcases j with ⟨⟨⟩,j⟩
  rw [Spire.gap]
  change _ = panelGap p _ ((s.q.arr false).panelEquiv.symm ((s.q.arr false).panelEquiv j))
  rw [Equiv.symm_apply_apply]
  rfl

lemma rental (valid : a.Valid) (rent : r.Valid) (lift : X.Lift) {t e : ℝ}
    (pos : 0 ≤ e) (le : e ≤ t) :
    t • X.farm.hrz (a.rows r.v) + (t - e) • X.P.xi ∈ X.G.weak := by
  have w := (a.valid_rows _).mpr rent.band
  have p := lift.plus w fun j => by
    rw [valid.panel_speed,gap_rows]
    exact rent.gap _
  have g := X.G.weak.add_mem (X.G.weak.smul_mem pos (lift.horiz w))
    (X.G.weak.smul_mem (sub_nonneg.mpr le) p)
  rwa [smul_add,← add_assoc,← add_smul,add_sub_cancel] at g

lemma height_of_lift (valid : a.Valid) (rent : r.Valid)
    {F : A.Fort a.fan} (solid : F.Solid) (i) (lift : (F.X i).Lift) :
    a.Height (F.X i) r where
  rate := rent.rate
  horiz := lift.horiz
  weak {z} hz := by
    have w := lift.horiz ((a.valid_rows _).mpr hz.band)
    have g := (F.X i).G.weak.add_mem w (rental valid rent lift le_rfl hz.pos.le)
    rw [grade_apply]
    rwa [map_sub,map_smul,map_sub,map_smul,sub_zero,← add_assoc,sub_add_cancel] at g
  access {z} hz := by
    have w := (a.valid_rows _).mpr hz.band
    obtain ⟨ε,⟨d,hd⟩,he,le⟩ := ((solid.width i w).and (Ioc_mem_nhdsGT hz.pos)).exists
    refine ⟨d,?_⟩
    have g := PointedCone.add_mem_algInterior hd (rental valid rent lift he.le le)
    rw [map_sub,map_smul,map_sub,map_smul,sub_smul] at g
    rw [grade_apply]
    convert g using 1
    abel

end Airspace
end OAI.NumberTheory.Langlands.LatticeModifications
