module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Extends
public import OAI.NumberTheory.Transcendence.Geo.Log.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-! # Wedge product of globally log-extendible forms -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open Analytic Geo DiffSpace

variable {K : Type} [Field K] {X Y : SchFT K} {i j k : ℤ}

section

attribute [local irreducible]
  sections sectionCup sectionOne
  LogFam.space LogFam.Map.space LogFam.spaceScalar

namespace AlgebraicGeometry.SFT

def algWedge (h : i+j=k) (a : X.AlgForms.E i) (b : X.AlgForms.E j) : X.AlgForms.E k :=
  ((NΓcup K).app (op X)).f h a b

def algOne (X : SchFT K) : X.AlgForms.E 0 :=
  sectionOne ((naiveSpaces K).obj X)

lemma map_algWedge (h : i+j=k) (a : X.AlgForms.E i) (b : X.AlgForms.E j) (f : Y ⟶ X) :
    ((NΓ K).map f.op).f k (algWedge h a b) =
      algWedge h (((NΓ K).map f.op).f i a) (((NΓ K).map f.op).f j b) :=
  (NΓcup K).naturality f.op h a b

lemma map_algOne (f : Y ⟶ X) :
    ((NΓ K).map f.op).f 0 (algOne X) = algOne Y :=
  map_sectionOne ((naiveSpaces K).map f)

lemma ExtendsLog.wedge (h : i+j=k) {a : X.AlgForms.E i} {b : X.AlgForms.E j}
    (ha : X.ExtendsLog a) (hb : X.ExtendsLog b) : X.ExtendsLog (algWedge h a b) := by
  intro S f
  obtain ⟨x, hx⟩ := ha S f
  obtain ⟨y, hy⟩ := hb S f
  rw [map_algWedge, ← hx, ← hy]
  exact ⟨_, sectionCup.naturality S.logJ.space h x y⟩

lemma extendsLog_one (X : SchFT K) : X.ExtendsLog (algOne X) := by
  intro S f
  rw [map_algOne]
  exact ⟨_, map_sectionOne S.logJ.space⟩

end AlgebraicGeometry.SFT

end

namespace OAI.NumberTheory.Transcendence.Geo

open SFT

lemma algFormGerm_wedge (h : i+j=k) (a : X.AlgForms.E i) (b : X.AlgForms.E j) (p : X.X) :
    algFormGerm (algWedge h a b) p = algFormGerm a p * algFormGerm b p := rfl

lemma algFormGerm_one (p : X.X) : algFormGerm (algOne X) p = 1 := rfl

variable (s : K →+* ℂ)

lemma asForm_wedge (h : i+j=k) (a : X.AlgForms.E i) (b : X.AlgForms.E j) :
    asForm s (algWedge h a b) = asForm s a * asForm s b :=
  asForm_mul s (algFormGerm_wedge h a b)

lemma asForm_one (X : SchFT K) : asForm s (algOne X) = 1 := by
  refine Form.ext_germ fun x hx => ?_
  rw [map_one, ← Form.raw_top, raw_asForm, algFormGerm_one, map_one]

end OAI.NumberTheory.Transcendence.Geo
