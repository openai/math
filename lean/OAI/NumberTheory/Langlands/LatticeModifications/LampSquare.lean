module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend
public import OAI.NumberTheory.Langlands.LatticeModifications.At
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight

/-! # Rigidity squares for comparisons of lights -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}

namespace Scene.Ready

variable [SealLaw] (h : A.Ready)
include h

theorem isoH {D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat} (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {r s : ℝ} {F G : (A.sec m).C ⟶ D}
    (a : A.Runs m p r F) (b : A.Runs m p s G)
    (i : (A.gen m).post F.h ≅ (A.gen m).post G.h) :
    ∃ j : F.h ≅ G.h, ∀ v, j.hom.app ((A.gen m).obj v) = i.hom.app v := by
  obtain ⟨j,q⟩ := h.iso hp a b i
  exact ⟨DG.isoH j,q⟩

theorem isoH₂ {C D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat} (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {r s : ℝ} {F : (A.sec m).C ⟶ C} {K : C ⟶ D} {G : (A.sec m).C ⟶ D}
    (a : A.Runs m p r (F ≫ K)) (b : A.Runs m p s G)
    (i : (A.gen m).post (F.h ⋙ K.h) ≅ (A.gen m).post G.h) :
    ∃ j : F.h ⋙ K.h ≅ G.h, ∀ v, j.hom.app ((A.gen m).obj v) = i.hom.app v := by
  let d := F.hComp K
  obtain ⟨j,t⟩ := h.isoH hp a b ((A.gen m).postIso d ≪≫ i)
  refine ⟨d.symm ≪≫ j,fun v => ?_⟩
  change (d.app _).inv ≫ j.hom.app _ = _
  rw [Iso.inv_comp_eq,t]
  rfl

end Scene.Ready

variable {σ : Type} {d : σ → ℕ} {M : Metal}

abbrev Light.Frame {D : DGCat.{0}} {G : Graph} (K : Light D M d)
    (R : Roll G (Line ℚ d) M.C.Obj) (g : G.Rep D.Obj) :=
  R.Frame ((g.post K.h).post (M.portrait d).view)

abbrev Metal.atLine (M : Metal) (t : Line ℚ d) :=
  (M.portrait d).view ⋙ (evaluation _ _).obj t

abbrev Light.trace {D : DGCat.{0}} (K : Light D M d) (t : Line ℚ d) :=
  K.h ⋙ M.atLine t

namespace Light.Frame

variable {D : DGCat.{0}} {G : Graph} {K : Light D M d}
  {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}

def iso (x : Frame K R g) (i t) (h : R.live i t) :
    (trace K t).obj (g.obj i) ≅ R.obj i t :=
  (x.vertex i).iso t h

end Light.Frame

variable {D : DGCat.{0}} {F : (A.sec m).C ⟶ D}
  {J : Light (A.sec m).C M d} {K : Light D M d}
  {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}

section
variable {z : G.Rep (A.sec m).C.Obj}


structure LampSquare (w : z.post F.h ≅ g)
    (x : Light.Frame J R z) (y : Light.Frame K R g) where
  iso : F.h ⋙ K.h ≅ J.h
  sq (i t) (u : R.live i t) :
    (M.atLine t).map (iso.hom.app (z.obj i)) ≫ (x.iso i t u).hom =
      (Light.trace K t).map (w.hom.app i) ≫ (y.iso i t u).hom

attribute [reassoc] LampSquare.sq

namespace LampSquare

variable {w : z.post F.h ≅ g}
  {x : Light.Frame J R z} {y : Light.Frame K R g}

def line (a : LampSquare w x y) (t : Line ℚ d) :
    F.h ⋙ Light.trace K t ≅ Light.trace J t :=
  Functor.isoWhiskerRight a.iso (M.atLine t)

@[reassoc] theorem line_sq (a : LampSquare w x y) (i t) (u : R.live i t) :
    (a.line t).hom.app (z.obj i) ≫ (x.iso i t u).hom =
      (Light.trace K t).map (w.hom.app i) ≫ (y.iso i t u).hom :=
  a.sq i t u

end LampSquare

end

variable [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw] {r s : ℝ}

-- Composite diagram-components unify faster
set_option backward.isDefEq.lazyProjDelta false

theorem Scene.Ready.sparseSquare_of_glows (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    Nonempty (LampSquare w x y) := by
  classical
  choose! t ht using cost
  let p := fun z => M.tariff v d (t z)
  have hp (z) : m.Complete (p z) :=
    m.complete (Probe.complete d ⟨M.price,v.complete⟩ (t z))
  let b := ((A.gen m).pre f).post (F.h ⋙ K.h)

  let a : b ≅ g.post K.h := Graph.Rep.isoPost w K.h
  obtain ⟨e,he⟩ := (PrismLaw.clean d v).agree pos (y.ofIso (Graph.Rep.isoPost a _)) x
  obtain ⟨i,hi⟩ := cover.post_extend_iso e
  obtain ⟨k,hk⟩ := h.isoH₂ (fun z _ => hp z)
    (fun z hz => (ht z hz).2.shows v) (fun z hz => (ht z hz).1.shows v) i
  refine ⟨⟨k,fun j t u => ?_⟩⟩
  change (M.atLine t).map (k.hom.app ((A.gen m).obj (f.obj j))) ≫ _ = _
  rw [hk,hi]
  exact he j t u

theorem Scene.Ready.sparseSquare (h : A.Ready) (v : M.Good)
    {f : G.Map A.seed} (cover : (A.gen m).Resolves f)
    (w : ((A.gen m).pre f).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R g)
    {c : Lab.Stencil σ ι} (u : c.Covers L)
    (one : Light.Shines J L c (A.sec m).P.price r)
    (two : Light.Shines (F ≫ K) L c (A.sec m).P.price s) :
    Nonempty (LampSquare w x y) := by
  refine h.sparseSquare_of_glows (r := r) (s := s) v cover w pos x y ?_
  intro z hz
  obtain ⟨t,p,rfl⟩ := u hz
  exact ⟨t,one p hz,two p hz⟩

variable {R : Roll A.seed (Line ℚ d) M.C.Obj} {g : A.seed.Rep D.Obj}

theorem Scene.Ready.lampSquare_of_glows (h : A.Ready) (v : M.Good)
    (w : (A.gen m).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R (A.gen m)) (y : Light.Frame K R g)
    (cost : ∀ z, z ∈ L.tube → ∃ t,
      Light.Glows J ((A.sec m).P.price z) t r ∧
      Light.Glows (F ≫ K) ((A.sec m).P.price z) t s) :
    Nonempty (LampSquare w x y) := by
  have t : (A.gen m).Resolves (.id _) :=
    ⟨fun i => ⟨i,.refl _,.id _⟩, fun e => e⟩
  exact h.sparseSquare_of_glows v t w pos x y cost

theorem Scene.Ready.lampSquare (h : A.Ready) (v : M.Good)
    (w : (A.gen m).post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R (A.gen m)) (y : Light.Frame K R g)
    {c : Lab.Stencil σ ι} (u : c.Covers L)
    (one : Light.Shines J L c (A.sec m).P.price r)
    (two : Light.Shines (F ≫ K) L c (A.sec m).P.price s) :
    Nonempty (LampSquare w x y) := by
  refine h.lampSquare_of_glows (r := r) (s := s) v w pos x y ?_
  intro z hz
  obtain ⟨t,p,rfl⟩ := u hz
  exact ⟨t,one p hz,two p hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications
