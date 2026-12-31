module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Store.Tether

/-!
# One cheap store

At a plain level, store the reservoir fee once. Its aperture and reservoir
formula persist when retagging.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark.Store

structure Neutral (s : Store S) (r : ℝ) : Prop where
  positive : 1 ≤ s.l
  nice : s.M.Nice
  loose : s.M.Loose (ankle S)
  price : s.M.farm.hrz S.principal - r • s.M.farm.cl s.e ∈ s.M.farm.special.gd.weak

/-- Consequence of RecastAPI. -/
def Reusable (S : Shape R) : Prop :=
  ∀ (s : Store S) {r}, s.Neutral r →
    ∀ {A : Ordnance S}, A.floor ≤ s.l → Reading A.D (Layer.plain S s.l) →
      ∃ X : A.Rig, s.Serves X r

structure Keeps (s : Store S) (b : Badge S R.home) (r : ℝ) : Prop where
  ready : s.Open b
  day : s.M.farm.Day S.dim
  charted : Charted s.M.space
  eff : VDivR.Eff s.e
  pos : 0 < r
  pours {A : Ordnance S} (ha : A.Armed) : ∀ᶠ X : A.Rig in atTop, s.Serves X r

theorem keeps
    [BuildAPI R] [AxleLaw S] [PlumbAxleLaw S] [ScreenAPI R] [ArmAPI R]
    (k : Keys S) (sp : Springboard S) (tall : Tall S) (re : Reusable S)
    (D : Setting R) (hw : Wakes R) (b : Badge S R.home) :
    ∀ᶠ l in atTop, ∃ (s : Store S) (r : ℝ), s.l = l ∧ s.Keeps b r := by
  obtain ⟨m,hm⟩ := Shape.eventually_ordHigh.mp (ArmAPI.armed S)
  filter_upwards [eventually_brim b D k sp hw,tall,eventually_ge_atTop m]
  rintro l ⟨h,br,M,n,lo,d,hc,y⟩ hr hl
  let s : Store S := ⟨l,M,d⟩
  let B : Ordnance S := ⟨D,0,ankle S,l,1,one_pos⟩
  have a : B.Armed := hm B hl
  obtain ⟨p⟩ := (sp D l).2
  let X : B.Rig := ⟨_,p,M,n,lo,le_rfl⟩
  obtain ⟨r,pos,ap⟩ := hr.small a X rfl _ y
  have e := Ordnance.Rig.turns_eff (X := X) a hc br.nonneg y.rational
  refine ⟨s,r,rfl,⟨hr.settled b,h,br,hc⟩,a.day_pump X,n.charted,e,pos,?_⟩
  intro A ha
  obtain ⟨p⟩ := (sp A.D l).2
  obtain ⟨_,sv⟩ := re s ⟨a.high,n,lo,ap⟩ (A := A.withFloor l) le_rfl p
  exact climbs ha (hm _ hl) sv

end Watermark.Store

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
