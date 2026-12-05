module

public import OAI.Yamabe.Surgery.CalibrationFamilies
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Alternating.Wedge

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P Q X : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Model X E]
  {p : P} {x : X}

variable {m n : ℕ}
  {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace SmoothFormFamilyAt
variable {a b : P → Form X U n}

lemma fr_iff :
    SmoothAt ⊤ (fun z : P × X => (a z.1 z.2).pull ((tangentBundle X).frame x z.2).toContinuousLinearMap) (p, x) ↔
      SmoothFormFamilyAt a p x := Iff.rfl

lemma fr (h : SmoothFormFamilyAt a p x) :
    SmoothAt ⊤ (fun z : P × X => (a z.1 z.2).pull ((tangentBundle X).frame x z.2).toContinuousLinearMap) (p, x) :=
  fr_iff.mpr h

lemma congr (ha : SmoothFormFamilyAt a p x) (h : ∀ᶠ z in 𝓝 (p, x), b z.1 z.2 = a z.1 z.2) :
    SmoothFormFamilyAt b p x := by
  apply fr_iff.mp
  exact ha.fr.congr_of_eventuallyEq (h.mono fun _ hz => congrArg (Alternating.pull _) hz)

lemma slice (ha : SmoothFormFamilyAt a p x) :
    ((1 : VectorBundle X U).forms n).SmoothSectionAt ⊤ (a p) x := by
  have hp : SmoothAt ⊤ (fun y => (p, y)) x := smoothAt_const.prodMk smoothAt_id
  exact ha.fr.comp hp

lemma of_slice {e : Form X U n} (he : ((1 : VectorBundle X U).forms n).SmoothSectionAt ⊤ e x)
    (p : P) :
    SmoothFormFamilyAt (fun _ => e) p x := by
  change SmoothAt ⊤ (fun y => (e y).pull ((tangentBundle X).frame x y).toContinuousLinearMap) x at he
  exact he.comp (smoothAt_snd (p := (p, x)))

lemma point (ha : SmoothFormFamilyAt a p x) : SmoothAt ⊤ (fun q => a q x) p := by
  let L := (tangentBundle X).frame x x
  have hs : SmoothAt ⊤ (fun q => (a q x).pull L.toContinuousLinearMap) p :=
    ha.fr.comp (f := fun q => (q, x)) (smoothAt_id.prodMk smoothAt_const)
  have h := hs.clm (Alternating.pullL L.symm.toContinuousLinearMap)
  apply h.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro q; ext v; simp

lemma reparam {r : Q → P} {q : Q} (ha : SmoothFormFamilyAt a (r q) x) (hr : SmoothAt ⊤ r q) :
    SmoothFormFamilyAt (fun t => a (r t)) q x := by
  have ht : SmoothAt ⊤ (fun z : Q × X => (r z.1, z.2)) (q, x) :=
    (hr.comp smoothAt_fst).prodMk smoothAt_snd
  exact ha.fr.comp_of_eq ht rfl

lemma iff_smoothAt (h : ∀ᶠ y in 𝓝 x, (tangentBundle X).frame x y = 1) :
    SmoothFormFamilyAt a p x ↔ SmoothAt ⊤ (fun z : P × X => a z.1 z.2) (p, x) := by
  rw [← fr_iff]
  constructor <;> intro ha <;> apply ha.congr_of_eventuallyEq
    <;> filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
    <;> rw [hz] <;> rfl

lemma of_smoothAt (h : ∀ᶠ y in 𝓝 x, (tangentBundle X).frame x y = 1)
    (ha : SmoothAt ⊤ (fun z : P × X => a z.1 z.2) (p, x)) : SmoothFormFamilyAt a p x :=
  (iff_smoothAt h).mpr ha

@[jet] lemma zero : SmoothFormFamilyAt (fun _ _ => (0 : Alternating E U n)) p x := by
  apply fr_iff.mp; simp only [Alternating.pull_zero]; exact smoothAt_const

@[jet] lemma add (ha : SmoothFormFamilyAt a p x) (hb : SmoothFormFamilyAt b p x) :
    SmoothFormFamilyAt (fun p x => a p x + b p x) p x :=
  ha.fr.add hb.fr

@[jet] lemma neg (ha : SmoothFormFamilyAt a p x) : SmoothFormFamilyAt (fun p x => -a p x) p x :=
  ha.fr.neg

@[jet] lemma sub (ha : SmoothFormFamilyAt a p x) (hb : SmoothFormFamilyAt b p x) :
    SmoothFormFamilyAt (fun p x => a p x - b p x) p x :=
  ha.fr.sub hb.fr

@[jet] lemma smul {c : P → X → ℝ} (hc : SmoothAt ⊤ (fun z : P × X => c z.1 z.2) (p, x))
    (ha : SmoothFormFamilyAt a p x) : SmoothFormFamilyAt (fun p x => c p x • a p x) p x :=
  hc.smul ha.fr

lemma const_smul (ha : SmoothFormFamilyAt a p x) (c : ℝ) : SmoothFormFamilyAt
    (fun p x => c • a p x) p x :=
  ha.smul smoothAt_const

@[jet] lemma map {L : P → X → U →L[ℝ] V} (hL : SmoothAt ⊤ (fun z : P × X => L z.1 z.2) (p, x))
    (ha : SmoothFormFamilyAt a p x) : SmoothFormFamilyAt (fun p x => Alternating.map (L p x) (a p x)) p x := by
  exact (hL.clm Alternating.mapL).clm_apply ha.fr

@[jet] lemma of1 {f : P → X → E →L[ℝ] U}
    (hf : (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt ⊤ (fun z : P × X => f z.1 z.2) (p, x)) :
    SmoothFormFamilyAt (fun p x => Alternating.of1 (f p x)) p x := by
  change SmoothAt ⊤ (fun z : P × X =>
    f z.1 z.2 ∘L ((tangentBundle X).frame x z.2).toContinuousLinearMap) (p, x) at hf
  exact hf.clm Alternating.equiv1.toContinuousLinearEquiv.toContinuousLinearMap

lemma to1 {a : P → Form X U 1} (ha : SmoothFormFamilyAt a p x) :
    (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt ⊤ (fun z : P × X => (a z.1 z.2).to1) (p, x) :=
  ha.fr.clm Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[jet] lemma redeg (ha : SmoothFormFamilyAt a p x) (h : n = m) :
    SmoothFormFamilyAt (fun p x => (a p x).castDegree h) p x := by cases h; exact ha

@[jet] lemma wedge (B : U →L[ℝ] V →L[ℝ] W)
    {b : P → Form X V m} (ha : SmoothFormFamilyAt a p x) (hb : SmoothFormFamilyAt b p x) :
    SmoothFormFamilyAt (fun p x => Alternating.wedge B (a p x) (b p x)) p x := by
  apply fr_iff.mp
  simp only [Alternating.pull_wedge]
  exact (ha.fr.clm (Alternating.wedgeL B)).clm_apply hb.fr

@[jet] lemma swedge {a : P → Form X ℝ m} (ha : SmoothFormFamilyAt a p x) (hb : SmoothFormFamilyAt b p x) :
    SmoothFormFamilyAt (fun p x => a p x ⋏ᵣ b p x) p x := ha.wedge _ hb

variable {e : P → Form X ℂ n} {a b : P → Form X ℝ n}

@[jet] lemma csmul {c : P → X → ℂ} (hc : SmoothAt ⊤ (fun z : P × X => c z.1 z.2) (p, x))
    (he : SmoothFormFamilyAt e p x) : SmoothFormFamilyAt (fun p x => c p x • e p x) p x :=
  hc.smul he.fr

lemma const_csmul (he : SmoothFormFamilyAt e p x) (c : ℂ) : SmoothFormFamilyAt
    (fun p x => c • e p x) p x :=
  he.csmul smoothAt_const

@[jet] lemma complexWedge {f : P → Form X ℂ m} (he : SmoothFormFamilyAt e p x) (hf : SmoothFormFamilyAt f p x) :
    SmoothFormFamilyAt (fun p x => e p x ⋏ᵢ f p x) p x := he.wedge _ hf

@[jet] lemma rePart (he : SmoothFormFamilyAt e p x) : SmoothFormFamilyAt (fun p x => rePart (e p x)) p x :=
  he.map (L := fun _ _ => Complex.reCLM) smoothAt_const

@[jet] lemma imPart (he : SmoothFormFamilyAt e p x) : SmoothFormFamilyAt (fun p x => imPart (e p x)) p x :=
  he.map (L := fun _ _ => Complex.imCLM) smoothAt_const

@[jet] lemma conjPart (he : SmoothFormFamilyAt e p x) : SmoothFormFamilyAt (fun p x => conjPart (e p x)) p x :=
  he.map (L := fun _ _ => (Complex.conjCLE : ℂ →L[ℝ] ℂ)) smoothAt_const

@[jet] lemma complex (ha : SmoothFormFamilyAt a p x) : SmoothFormFamilyAt (fun p x => complex (a p x)) p x :=
  ha.map (L := fun _ _ => Complex.ofRealCLM) smoothAt_const

@[jet] lemma complexPair (ha : SmoothFormFamilyAt a p x) (hb : SmoothFormFamilyAt b p x) :
    SmoothFormFamilyAt (fun p x => complexPair (a p x) (b p x)) p x :=
  ha.complex.add (hb.complex.const_csmul _)

variable {e : P → Form X ℂ 1}

@[jet] lemma complexArea (he : SmoothFormFamilyAt e p x) : SmoothFormFamilyAt (fun p x => complexArea (e p x)) p x :=
  he.rePart.swedge he.imPart

lemma complexGram (he : SmoothFormFamilyAt e p x) :
    (((tangentBundle X).hom (tangentBundle X).dual).pull Prod.snd).SmoothSectionAt ⊤
      (fun z : P × X => complexGram (e z.1 z.2)) (p, x) := by
  have h : SmoothAt ⊤ (fun z : P × X =>
      (e z.1 z.2).to1 ∘L ((tangentBundle X).frame x z.2).toContinuousLinearMap) (p, x) := he.to1
  have hs : SmoothAt ⊤ (fun _ : P × X => Gram.std ℂ) (p, x) := smoothAt_const
  exact ((hs.clm_comp h).clm_flip.clm_comp h).clm_flip

end SmoothFormFamilyAt
end Yamabe.Surgery

end

end OAI
