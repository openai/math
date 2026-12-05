module

public import OAI.Yamabe.Surgery.CoframeWedge
public import OAI.Yamabe.Manifolds.FormWedge
public import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-! # Smoothness of complex wedge operations -/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Manifolds
open Surgery
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type*}
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n : ℕ} {k : ℕ∞} {s : Set X} {x : X}
  {P : VectorBundle X E}
  {a b : X → Alternating E ℝ m}
  {e : X → Alternating E ℂ m} {f : X → Alternating E ℂ n} {u : X → Alternating E ℂ 1} {c : X → ℂ}

@[jet, aos A] lemma Bundle.SmoothSectionWithin.rePart
    (he : (P.alternatingTensors 1 m).SmoothSectionWithin k e s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => rePart (e y)) s x :=
  he.alternatingTensors_map_one (f := fun _ => Complex.reCLM) smoothWithin_const

@[jet, aos A] lemma Bundle.SmoothSectionWithin.imPart
    (he : (P.alternatingTensors 1 m).SmoothSectionWithin k e s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => imPart (e y)) s x :=
  he.alternatingTensors_map_one (f := fun _ => Complex.imCLM) smoothWithin_const

@[jet, aos A] lemma Bundle.SmoothSectionWithin.complex
    (ha : (P.alternatingTensors 1 m).SmoothSectionWithin k a s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => complex (a y)) s x :=
  ha.alternatingTensors_map_one (f := fun _ => Complex.ofRealCLM) smoothWithin_const

@[jet, aos A] lemma Bundle.SmoothSectionWithin.conjPart
    (he : (P.alternatingTensors 1 m).SmoothSectionWithin k e s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => conjPart (e y)) s x :=
  he.alternatingTensors_map_one (f := fun _ => Complex.conjCLE.toContinuousLinearMap) smoothWithin_const

@[jet, aos A] lemma Bundle.SmoothSectionWithin.alternatingTensors_csmul
    (hc : SmoothWithin k c s x) (he : (P.alternatingTensors 1 m).SmoothSectionWithin k e s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => c y • e y) s x :=
  he.alternatingTensors_map_one (hc.clm (ContinuousLinearMap.mul ℝ ℂ))

@[jet, aos A] lemma Bundle.SmoothSectionWithin.pairC
    (ha : (P.alternatingTensors 1 m).SmoothSectionWithin k a s x) (hb : (P.alternatingTensors 1 m).SmoothSectionWithin k b s x) :
    (P.alternatingTensors 1 m).SmoothSectionWithin k (fun y => complexPair (a y) (b y)) s x :=
  ha.complex.add (hb.complex.alternatingTensors_csmul smoothWithin_const)

@[jet, aos A] lemma Bundle.SmoothSectionWithin.cwedge
    (he : (P.alternatingTensors 1 m).SmoothSectionWithin k e s x) (hf : (P.alternatingTensors 1 n).SmoothSectionWithin k f s x) :
    (P.alternatingTensors 1 (m+n)).SmoothSectionWithin k (fun y => e y ⋏ᵢ f y) s x :=
  he.alternatingTensors_wedge_one (L := fun _ => ContinuousLinearMap.mul ℝ ℂ) hf smoothWithin_const

@[jet, aos A] lemma Bundle.SmoothSectionWithin.areaC
    (hu : (P.alternatingTensors 1 1).SmoothSectionWithin k u s x) :
    (P.alternatingTensors 1 2).SmoothSectionWithin k (fun y => complexArea (u y)) s x := by
  unfold Surgery.complexArea
  exact Bundle.SmoothSectionWithin.alternatingTensors_scalarWedge (S := 1) (P := P) (a := fun y => Surgery.rePart (u y))
      (β := fun y => Surgery.imPart (u y)) hu.rePart hu.imPart

@[jet, aos A] lemma Bundle.SmoothSectionWithin.gramC
    (hu : (P.alternatingTensors 1 1).SmoothSectionWithin k u s x) :
    (P.hom P.dual).SmoothSectionWithin k (fun y => complexGram (u y)) s x := by
  have hg : ((1 : VectorBundle X ℂ).hom (1 : VectorBundle X ℂ).dual).SmoothSectionWithin k (fun _ => Gram.std ℂ) s x :=
    (show SmoothWithin k (fun _ => Gram.std ℂ) s x from smoothWithin_const)
  have h := hu.alternatingTensors_to1
  exact ((hg.clm_comp h).clm_flip.clm_comp h).clm_flip

@[jet] lemma SmoothWithin.rePart
    (he : SmoothWithin k e s x) :
    SmoothWithin k (fun y => rePart (e y)) s x :=
  Bundle.SmoothSectionWithin.rePart (P := 1) (e := e) he

@[jet] lemma SmoothWithin.imPart
    (he : SmoothWithin k e s x) :
    SmoothWithin k (fun y => imPart (e y)) s x :=
  Bundle.SmoothSectionWithin.imPart (P := 1) (e := e) he

@[jet] lemma SmoothWithin.complex
    (ha : SmoothWithin k a s x) :
    SmoothWithin k (fun y => complex (a y)) s x :=
  Bundle.SmoothSectionWithin.complex (P := 1) (a := a) ha

@[jet] lemma SmoothWithin.conjPart
    (he : SmoothWithin k e s x) :
    SmoothWithin k (fun y => conjPart (e y)) s x :=
  Bundle.SmoothSectionWithin.conjPart (P := 1) (e := e) he

@[jet] lemma SmoothWithin.pairC
    (ha : SmoothWithin k a s x) (hb : SmoothWithin k b s x) :
    SmoothWithin k (fun y => complexPair (a y) (b y)) s x :=
  Bundle.SmoothSectionWithin.pairC (P := 1) (a := a) (b := b) ha hb

@[jet] lemma SmoothWithin.cwedge
    (he : SmoothWithin k e s x) (hf : SmoothWithin k f s x) :
    SmoothWithin k (fun y => e y ⋏ᵢ f y) s x :=
  Bundle.SmoothSectionWithin.cwedge (P := 1) (e := e) (f := f) he hf

@[jet] lemma SmoothWithin.areaC
    (hu : SmoothWithin k u s x) :
    SmoothWithin k (fun y => complexArea (u y)) s x :=
  Bundle.SmoothSectionWithin.areaC (P := 1) (u := u) hu

@[jet] lemma SmoothWithin.gramC
    (hu : SmoothWithin k u s x) :
    SmoothWithin k (fun y => complexGram (u y)) s x :=
  Bundle.SmoothSectionWithin.gramC (P := 1) (u := u) hu

end Yamabe.Manifolds

end

end OAI
